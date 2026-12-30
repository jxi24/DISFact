import DISFact.Assembly.NonVacuityLadderHard
import DISFact.Assembly.NonVacuityLadderPole

/-!
# [P5.V.1.L8] The exact ladder cut as one dominated integral

The integrand over `p = (k⁺, k_T)`, `y`, `r`, `w` has an integrable bound that depends neither on the regulator `η` nor on `ε`
for `|Re ε| ≤ 1/4`. So the limit `η → 0⁺` and the value at `ε = 0` are taken under the integral.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR

/-- **[P5.V.1.L8.d1]** The measure on `(p, y, r, w)`: `0 < y < 1`, `r > 0`. -/
noncomputable def ladMu : Measure (LF.Momentum × (ℝ × (ℝ × ℝ))) :=
  (volume : Measure LF.Momentum).prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod volume))

/-- **[P5.V.1.L8.d2]** The integrand of the exact ladder cut. -/
noncomputable def ladF (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (α β : ℂ) (Pp Pm x qm η : ℝ) (ε : ℂ)
    (q : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℂ :=
  (if 0 < q.1.1 - x then (((q.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * (((q.2.1 * (1 - q.2.1) : ℝ) : ℂ) ^ (-ε) *
    ((q.2.2.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η q.1 q.2.1 q.2.2.1 q.2.2.2))

/-- **[P5.V.1.L8.d3]** The bound in `r` and `w`. -/
noncomputable def ladB2 (qm : ℝ) (q : ℝ × ℝ) : ℝ :=
  (Ioo (0 : ℝ) (2 * qm + 1)).indicator (fun r => (2 + 2 * qm) * r ^ (-(1 / 2) : ℝ)) q.1 *
    (Icc (-(2 * qm + 1)) (2 * qm + 1)).indicator (fun _ => 1) q.2

/-- **[P5.V.1.L8.d4]** The bound in `y`. -/
noncomputable def ladBy (y : ℝ) : ℝ := (y * (1 - y)) ^ (-(1 / 4) : ℝ)

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm Pp Pm : ℝ} {α β : ℂ}

/-- **[P5.V.1.L8.a1]** The bound in `r` and `w` is integrable. -/
theorem integrable_ladB2 (hq : 0 < qm) : Integrable (ladB2 qm) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have h1 : Integrable ((Ioo (0 : ℝ) (2 * qm + 1)).indicator fun r => (2 + 2 * qm) * r ^ (-(1 / 2) : ℝ))
      (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioo).2
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith)).2 (by norm_num)).const_mul _)).integrableOn
  have h2 : Integrable ((Icc (-(2 * qm + 1)) (2 * qm + 1)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  exact h1.mul_prod h2

/-- **[P5.V.1.L8.a2]** The bound in `y` is integrable. -/
theorem integrable_ladBy : Integrable ladBy (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h := betaIntegral_convergent (u := (3 / 4 : ℝ)) (v := (3 / 4 : ℝ)) (by simp) (by simp)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine IntegrableOn.congr_fun h.norm (fun y hy => ?_) measurableSet_Ioo
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  have e : (1 - y : ℂ) = ((1 - y : ℝ) : ℂ) := by push_cast; ring
  simp only [ladBy]
  rw [norm_mul, e, norm_cpow_eq_rpow_re_of_pos hy.1, norm_cpow_eq_rpow_re_of_pos h1, Real.mul_rpow hy.1.le h1.le]
  norm_num

/-- **[P5.V.1.L8.a3]** The power of `r` below the bound. -/
theorem norm_rpow_le (hq : 0 < qm) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (hW : r < 2 * qm + 1) :
    ‖(r : ℂ) ^ (-2 * ε)‖ ≤ (2 + 2 * qm) * r ^ (-(1 / 2) : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hε
  have e : (-2 * ε).re = -2 * ε.re := by simp
  rw [norm_cpow_eq_rpow_re_of_pos hr, e, show -2 * ε.re = (1 / 2 - 2 * ε.re) + -(1 / 2) by ring, Real.rpow_add hr]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
  rcases le_total r 1 with h | h
  · exact (Real.rpow_le_one hr.le h (by linarith)).trans (by linarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 / 2 - 2 * ε.re ≤ 1)).trans ?_
    rw [Real.rpow_one]; linarith

/-- **[P5.V.1.L8.a4]** The power of `y (1 - y)` below the bound. -/
theorem norm_ypow_le {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖((y * (1 - y) : ℝ) : ℂ) ^ (-ε)‖ ≤ ladBy y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hε
  have h3 : 0 < 1 - y := sub_pos.2 hy.2
  rw [norm_cpow_eq_rpow_re_of_pos (mul_pos hy.1 h3), ladBy]
  exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hy.1 h3) (by nlinarith [hy.1]) (by simp; linarith)

/-- **[P5.V.1.L8.a] Density times kernel is bounded** on the physical region, uniformly in `η`, and has bounded support. -/
theorem ladH_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (α β : ℂ) (Pp Pm : ℝ) :
    ∃ C, 0 ≤ C ∧ (∀ η p y r w, 0 < p.1 - x → y ∈ Ioo (0 : ℝ) 1 → ‖ladH G α β Pp Pm x qm η p y r w‖ ≤ C) ∧
      ∀ η p y r w, 0 < p.1 - x → ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) →
        ladH G α β Pp Pm x qm η p y r w = 0 := by
  obtain ⟨C, hC, hb⟩ := lker_bound hx hq α β Pp Pm
  have hz : ∀ η (p : LF.Momentum) (y r w : ℝ), 0 < p.1 - x → ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) →
      ladH G α β Pp Pm x qm η p y r w = 0 := by
    intro η p y r w hX h
    unfold ladH
    by_cases h1 : p.1 < 1
    · have h2 : 2 * (p.1 - x) * qm ≤ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 := not_lt.1 fun h3 => h ⟨h1, h3⟩
      rw [hG.minus, zero_mul]
      rw [sub_nonneg, le_div_iff₀ (by linarith)]
      linarith
    · rw [hG.edge _ _ _ (not_lt.1 h1), zero_mul]
  refine ⟨L * C, by positivity, fun η p y r w hX hy => ?_, hz⟩
  by_cases h : p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  swap
  · rw [hz η p y r w hX h, norm_zero]; positivity
  unfold ladH
  set u := (w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm with hu
  have hu0 : u < 0 := by
    rw [hu, sub_neg, div_lt_iff₀ (by linarith)]; linarith [h.2]
  obtain ⟨c1, c2⟩ := lcm'_mem (m := ‖p.2‖) (s := w ^ 2 + r ^ 2) (w := w) hX hy.1.le hy.2.le (by nlinarith [sq_nonneg r])
  have h1y : 0 < 1 - y := sub_pos.2 hy.2
  have hk := hb η ((1 - y) * (p.1 - x)) (lcm' (p.1 - x) ‖p.2‖ y (w ^ 2 + r ^ 2) w) u (by positivity)
    (by nlinarith [hy.1, h.1]) c1 (by rw [hu, sub_add_cancel]; exact c2) hu0
  have hg : ‖G p.1 u p.2‖ ≤ L * |u| := by
    have := hG.lip p.1 u 0 p.2
    rwa [hG.minus p.1 0 p.2 le_rfl, sub_zero, sub_zero] at this
  rw [norm_mul]
  calc _ ≤ (L * |u|) * ‖lker α β Pp Pm x qm η ((1 - y) * (p.1 - x)) (lcm' (p.1 - x) ‖p.2‖ y (w ^ 2 + r ^ 2) w)‖ :=
        mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ = L * (‖lker α β Pp Pm x qm η ((1 - y) * (p.1 - x)) (lcm' (p.1 - x) ‖p.2‖ y (w ^ 2 + r ^ 2) w)‖ * |u|) := by ring
    _ ≤ L * C := mul_le_mul_of_nonneg_left hk hL

/-- **[P5.V.1.L8.a5]** Measurability of the kernel. -/
theorem measurable_lker (η : ℝ) : Measurable fun q : ℝ × ℝ => lker α β Pp Pm x qm η q.1 q.2 := by
  have a1 : Measurable fun q : ℝ × ℝ => lkS x qm q.1 q.2 := by unfold lkS; fun_prop
  have a2 : Measurable fun q : ℝ × ℝ => lkN1 x qm q.1 q.2 := by unfold lkN1 lkS lkD; fun_prop
  have a3 : Measurable fun q : ℝ × ℝ => lkN2 Pp Pm x qm q.1 q.2 := by unfold lkN2 lkS lkD; fun_prop
  unfold lker
  exact (measurable_ofReal.comp ((a1.pow_const 2).add_const _).inv).mul
    (((measurable_ofReal.comp a2).const_mul α).add ((measurable_ofReal.comp a3).const_mul β))

/-- **[P5.V.1.L8.a6]** Measurability of `c⁻`. -/
theorem measurable_lcm' : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) =>
    lcm' (q.1.1 - x) ‖q.1.2‖ q.2.1 (q.2.2.2 ^ 2 + q.2.2.1 ^ 2) q.2.2.2 := by
  have m1 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => q.2.1 := by fun_prop
  have m2 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => q.2.1 * (1 - q.2.1) := by fun_prop
  have m3 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => Real.sqrt (q.2.1 * (1 - q.2.1)) :=
    Real.continuous_sqrt.measurable.comp m2
  have m4 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => ‖q.1.2‖ := by fun_prop
  have m5 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => q.2.2.2 := by fun_prop
  have m6 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => q.2.2.2 ^ 2 + q.2.2.1 ^ 2 := by fun_prop
  have m7 : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => 2 * (q.1.1 - x) := by fun_prop
  exact ((((m1.const_sub 1).mul (m4.pow_const 2)).sub (((m3.const_mul 2).mul m4).mul m5)).add (m1.mul m6)).div m7

/-- **[P5.V.1.L8.a7]** Measurability of the density. -/
theorem measurable_ladG (hG : StruckDens G M L) : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) =>
    G q.1.1 ((q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2) / (2 * (q.1.1 - x)) - qm) q.1.2 :=
  hG.meas.comp (f := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) =>
    (q.1.1, (q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2) / (2 * (q.1.1 - x)) - qm, q.1.2)) (by fun_prop)

/-- **[P5.V.1.L8.a8]** Measurability of `c⁺`. -/
theorem measurable_ladCp : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => (1 - q.2.1) * (q.1.1 - x) := by fun_prop

section Irr

attribute [local irreducible] lker lcm'

/-- **[P5.V.1.L8.a9]** Measurability of the kernel in all variables. -/
theorem measurable_ladK (η : ℝ) : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) =>
    lker α β Pp Pm x qm η ((1 - q.2.1) * (q.1.1 - x)) (lcm' (q.1.1 - x) ‖q.1.2‖ q.2.1 (q.2.2.2 ^ 2 + q.2.2.1 ^ 2) q.2.2.2) :=
  Measurable.comp (g := fun c : ℝ × ℝ => lker α β Pp Pm x qm η c.1 c.2)
    (f := fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => ((1 - q.2.1) * (q.1.1 - x),
      lcm' (q.1.1 - x) ‖q.1.2‖ q.2.1 (q.2.2.2 ^ 2 + q.2.2.1 ^ 2) q.2.2.2))
    (measurable_lker (α := α) (β := β) (Pp := Pp) (Pm := Pm) (x := x) (qm := qm) η)
    (Measurable.prodMk (measurable_ladCp (x := x)) (measurable_lcm' (x := x)))

/-- **[P5.V.1.L8.a10]** Joint measurability. -/
theorem measurable_ladH (hG : StruckDens G M L) (η : ℝ) :
    Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => ladH G α β Pp Pm x qm η q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold ladH
  exact Measurable.mul (measurable_ladG (x := x) (qm := qm) hG) (measurable_ladK (α := α) (β := β) (Pp := Pp) (Pm := Pm) η)

end Irr

/-- **[P5.V.1.L8.b1]** The bound at fixed `p` and `y`. -/
theorem ladH_le_B2 {C : ℝ} {p : LF.Momentum} {η : ℝ} (hX : 0 < p.1 - x) (hx : 0 < x) (hq : 0 < qm) {y : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ r w, ‖ladH G α β Pp Pm x qm η p y r w‖ ≤ C)
    (h2 : ∀ r w, ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) → ladH G α β Pp Pm x qm η p y r w = 0)
    {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (w : ℝ) :
    ‖(r : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y r w‖ ≤ C * ladB2 qm (r, w) := by
  have hB : 0 ≤ ladB2 qm (r, w) := by
    unfold ladB2
    refine mul_nonneg (indicator_nonneg (fun r hr => ?_) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have := Real.rpow_nonneg hr.1.le (-(1 / 2)); positivity
  by_cases h : p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  swap
  · rw [h2 r w h, mul_zero, norm_zero]; positivity
  have h3 : w ^ 2 + r ^ 2 < 2 * qm := by nlinarith [h.1, h.2, sq_nonneg ‖p.2‖]
  have h4 : r < 2 * qm + 1 := by nlinarith [sq_nonneg w, sq_nonneg (r - 1)]
  have h5 : |w| ≤ 2 * qm + 1 := by
    have := sq_abs w
    nlinarith [sq_nonneg r, sq_nonneg (|w| - 1)]
  unfold ladB2
  dsimp only
  rw [indicator_of_mem (show r ∈ Ioo 0 (2 * qm + 1) from ⟨hr, h4⟩), indicator_of_mem (abs_le.1 h5 : w ∈ Icc _ _), mul_one,
    norm_mul, mul_comm]
  exact mul_le_mul (h1 r w) (norm_rpow_le hq hε hr h4) (norm_nonneg _) hC

/-- **[P5.V.1.L8.b2]** The integrand at fixed `p` and `y` is integrable, and [P5.V.1.L7.d2] is its integral. -/
theorem ladIn_eq (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (η : ℝ) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4)
    {p : LF.Momentum} (hX : 0 < p.1 - x) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) ∧
    ladIn G α β Pp Pm x qm η ε p y = ∫ q : ℝ × ℝ, (q.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y q.1 q.2
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨C, hC, b1, b2⟩ := ladH_bound hG hL hx hq α β Pp Pm
  have hm : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y q.1 q.2 :=
    ((measurable_ofReal.comp measurable_fst).pow_const _).mul
      ((measurable_ladH hG η).comp (f := fun q : ℝ × ℝ => (p, y, q.1, q.2)) (by fun_prop))
  have hae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  have hI : Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrable_ladB2 hq).const_mul C).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae] with q hq'
    exact ladH_le_B2 hX hx hq hC (fun r w => b1 η p y r w hX hy) (fun r w => b2 η p y r w hX) hε hq' q.2
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI, ladIn]
  simp only [integral_const_mul]

/-- **[P5.V.1.L8.b]** At fixed `p` the integral over `r` and `w` is bounded and continuous in `0 < y < 1`, `η > 0`. -/
theorem ladIn_cont (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) {η : ℝ} (hη : 0 < η) {ε : ℂ}
    (hε : |ε.re| ≤ 1 / 4) {p : LF.Momentum} (hX : 0 < p.1 - x) :
    ContinuousOn (ladIn G α β Pp Pm x qm η ε p) (Ioo 0 1) ∧ ∃ C, ∀ y ∈ Ioo (0 : ℝ) 1, ‖ladIn G α β Pp Pm x qm η ε p y‖ ≤ C := by
  obtain ⟨C, hC, b1, b2⟩ := ladH_bound hG hL hx hq α β Pp Pm
  have hae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  have hB := (integrable_ladB2 hq).const_mul C
  have hbd : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      ‖(q.1 : ℂ) ^ (-2 * ε) * ladH G α β Pp Pm x qm η p y q.1 q.2‖ ≤ C * ladB2 qm q := fun y hy => by
    filter_upwards [hae] with q hq'
    exact ladH_le_B2 hX hx hq hC (fun r w => b1 η p y r w hX hy) (fun r w => b2 η p y r w hX) hε hq' q.2
  constructor
  · refine ContinuousOn.congr ?_ fun y hy => (ladIn_eq hG hL hx hq η hε hX hy).2
    refine continuousOn_of_dominated (fun y hy => (ladIn_eq hG hL hx hq η hε hX hy).1.aestronglyMeasurable) hbd hB
      (Eventually.of_forall fun q => Continuous.continuousOn ?_)
    have h1 : Continuous fun q : ℝ × ℝ => lker α β Pp Pm x qm η q.1 q.2 := by
      have h : ∀ q : ℝ × ℝ, lkS x qm q.1 q.2 ^ 2 + η ^ 2 ≠ 0 := fun q => by positivity
      have hS : Continuous fun q : ℝ × ℝ => lkS x qm q.1 q.2 := by unfold lkS; fun_prop
      have h3 : Continuous fun q : ℝ × ℝ => (lkS x qm q.1 q.2 ^ 2 + η ^ 2)⁻¹ :=
        Continuous.inv₀ ((hS.pow 2).add continuous_const) h
      have h4 : Continuous fun q : ℝ × ℝ => lkN1 x qm q.1 q.2 := by unfold lkN1 lkS lkD; fun_prop
      have h5 : Continuous fun q : ℝ × ℝ => lkN2 Pp Pm x qm q.1 q.2 := by unfold lkN2 lkS lkD; fun_prop
      unfold lker
      fun_prop
    have h2 : Continuous fun y : ℝ => lcm' (p.1 - x) ‖p.2‖ y (q.2 ^ 2 + q.1 ^ 2) q.2 := by unfold lcm'; fun_prop
    unfold ladH
    exact continuous_const.mul (continuous_const.mul (h1.comp (f := fun y : ℝ => ((1 - y) * (p.1 - x),
      lcm' (p.1 - x) ‖p.2‖ y (q.2 ^ 2 + q.1 ^ 2) q.2)) (((continuous_const.sub continuous_id).mul continuous_const).prodMk h2)))
  · refine ⟨∫ q, C * ladB2 qm q ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), fun y hy => ?_⟩
    rw [(ladIn_eq hG hL hx hq η hε hX hy).2]
    exact norm_integral_le_of_norm_le hB (hbd y hy)

/-! ### The total integral -/

/-- **[P5.V.1.L8.c1]** Almost everywhere `0 < y < 1` and `r > 0`. -/
theorem ladMu_ae : ∀ᵐ q ∂ladMu, q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < q.2.2.1 := by
  have h1 : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod volume)),
      z.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.2.1 := by
    refine (Measure.quasiMeasurePreserving_fst.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)).and ?_
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun z : ℝ × ℝ => 0 < z.1) ?_
    exact Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  exact Measure.quasiMeasurePreserving_snd.ae (p := fun z : ℝ × (ℝ × ℝ) => z.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.2.1) h1

/-- **[P5.V.1.L8.c] The integrable bound** of the integrand, uniform in `η` and in `|Re ε| ≤ 1/4`. -/
theorem ladF_dom (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (α β : ℂ) (Pp Pm : ℝ) :
    ∃ B : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ, Integrable B ladMu ∧ ∀ᵐ q ∂ladMu, ∀ (η : ℝ) (ε : ℂ), |ε.re| ≤ 1 / 4 →
      ‖ladF G α β Pp Pm x qm η ε q‖ ≤ B q := by
  obtain ⟨C, hC, b1, b2⟩ := ladH_bound hG hL hx hq α β Pp Pm
  refine ⟨fun q => outDom x qm 1 q.1 * (ladBy q.2.1 * (C * ladB2 qm q.2.2)),
    (integrable_outDom hq (by norm_num)).mul_prod (integrable_ladBy.mul_prod ((integrable_ladB2 hq).const_mul C)), ?_⟩
  filter_upwards [ladMu_ae] with q hq' η ε hε
  obtain ⟨hy, hr⟩ := hq'
  have hB : 0 ≤ ladB2 qm q.2.2 := by
    unfold ladB2
    refine mul_nonneg (indicator_nonneg (fun r hr => ?_) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have := Real.rpow_nonneg hr.1.le (-(1 / 2)); positivity
  have hy0 : 0 ≤ ladBy q.2.1 := Real.rpow_nonneg (mul_nonneg hy.1.le (sub_pos.2 hy.2).le) _
  have ho : 0 ≤ outDom x qm 1 q.1 := by
    unfold outDom; split_ifs with h
    · exact Real.rpow_nonneg h.1.1.le _
    · exact le_rfl
  have hR : 0 ≤ outDom x qm 1 q.1 * (ladBy q.2.1 * (C * ladB2 qm q.2.2)) := by positivity
  unfold ladF
  split_ifs with hX
  swap
  · rw [zero_mul, norm_zero]; exact hR
  by_cases h : q.1.1 < 1 ∧ q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2 < 2 * (q.1.1 - x) * qm
  swap
  · rw [b2 η q.1 q.2.1 q.2.2.1 q.2.2.2 hX h]; simpa using hR
  have h3 : outDom x qm 1 q.1 = (q.1.1 - x)⁻¹ := by
    unfold outDom
    rw [ite_eq_left ⟨⟨hX, h.1⟩, by nlinarith [h.2, sq_nonneg q.2.2.2, sq_nonneg q.2.2.1]⟩, Real.rpow_neg_one]
  rw [norm_mul, norm_mul, h3, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hX)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hX).le
  exact mul_le_mul (norm_ypow_le hε hy) (ladH_le_B2 hX hx hq hC (fun r w => b1 η q.1 q.2.1 r w hX hy)
    (fun r w => b2 η q.1 q.2.1 r w hX) hε hr q.2.2.2) (norm_nonneg _) hy0

/-- **[P5.V.1.L8.c2]** The integrand is measurable. -/
theorem measurable_ladF (hG : StruckDens G M L) (η : ℝ) (ε : ℂ) : Measurable (ladF G α β Pp Pm x qm η ε) := by
  unfold ladF
  refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const) ?_
  exact ((measurable_ofReal.comp (by fun_prop)).pow_const _).mul
    (((measurable_ofReal.comp (by fun_prop)).pow_const _).mul (measurable_ladH hG η))

/-- **[P5.V.1.L8.d] Fubini:** the total integral as iterated integral over `p`, `y`, and [P5.V.1.L7.d2]. -/
theorem integral_ladF (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (η : ℝ) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) :
    ∫ q, ladF G α β Pp Pm x qm η ε q ∂ladMu = ∫ p : LF.Momentum, if 0 < p.1 - x then
      (((p.1 - x)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ladIn G α β Pp Pm x qm η ε p y else 0 := by
  obtain ⟨B, hB, hb⟩ := ladF_dom hG hL hx hq α β Pp Pm
  have hI : Integrable (ladF G α β Pp Pm x qm η ε) ladMu :=
    hB.mono' (measurable_ladF hG η ε).aestronglyMeasurable (hb.mono fun q h => h η ε hε)
  unfold ladMu at hI ⊢
  rw [integral_prod _ hI]
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_right_ae] with p hp
  split_ifs with hX
  swap
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    simp only [ladF]
    rw [ite_eq_right hX, zero_mul]; rfl
  rw [integral_prod _ hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [(ladIn_eq hG hL hx hq η hε hX hy).2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ladF]
  rw [ite_eq_left hX]

/-- **[P5.V.1.L8.e1]** The regulated propagators at `S ≠ 0`. -/
theorem tendsto_reg {S : ℝ} (hS : S ≠ 0) :
    Tendsto (fun η : ℝ => (((S ^ 2 + η ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((S ^ 2 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have h1 : Continuous fun η : ℝ => S ^ 2 + η ^ 2 := by fun_prop
  have hc : ContinuousAt (fun η : ℝ => (((S ^ 2 + η ^ 2)⁻¹ : ℝ) : ℂ)) 0 :=
    continuous_ofReal.continuousAt.comp (h1.continuousAt.inv₀ (by positivity))
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **[P5.V.1.L8.e] The limit `η → 0⁺`** under the integral. -/
theorem tendsto_ladF (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) :
    Tendsto (fun η : ℝ => ∫ q, ladF G α β Pp Pm x qm η ε q ∂ladMu) (𝓝[>] 0) (𝓝 (∫ q, ladF G α β Pp Pm x qm 0 ε q ∂ladMu)) := by
  obtain ⟨B, hB, hb⟩ := ladF_dom hG hL hx hq α β Pp Pm
  obtain ⟨-, -, -, b2⟩ := ladH_bound hG hL hx hq α β Pp Pm
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun η => (measurable_ladF hG η ε).aestronglyMeasurable)
    (Eventually.of_forall fun η => hb.mono fun q h => h η ε hε) hB ?_
  filter_upwards [ladMu_ae] with q hq'
  obtain ⟨hy, -⟩ := hq'
  unfold ladF
  split_ifs with hX
  swap
  · simp only [zero_mul]; exact tendsto_const_nhds
  refine Tendsto.const_mul _ (Tendsto.const_mul _ (Tendsto.const_mul _ ?_))
  by_cases h : q.1.1 < 1 ∧ q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2 < 2 * (q.1.1 - x) * qm
  swap
  · simp only [fun η => b2 η q.1 q.2.1 q.2.2.1 q.2.2.2 hX h]; exact tendsto_const_nhds
  unfold ladH
  refine Tendsto.const_mul _ ?_
  obtain ⟨-, c2⟩ := lcm'_mem (m := ‖q.1.2‖) (s := q.2.2.2 ^ 2 + q.2.2.1 ^ 2) (w := q.2.2.2) hX hy.1.le hy.2.le
    (by nlinarith [sq_nonneg q.2.2.1])
  have h1y : 0 < 1 - q.2.1 := sub_pos.2 hy.2
  have hu0 : (q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2) / (2 * (q.1.1 - x)) - qm < 0 := by
    rw [sub_neg, div_lt_iff₀ (by linarith)]; linarith [h.2]
  obtain ⟨s1, -, -⟩ := lkS_bound (cp := (1 - q.2.1) * (q.1.1 - x)) hx hq (by positivity) (c2.trans_eq (sub_add_cancel _ qm).symm) hu0
  unfold lker
  refine Tendsto.mul_const _ (tendsto_reg (abs_pos.1 (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.2 hu0.ne)) s1)))

/-- **[P5.V.1.L8.f] The total integral at `η = 0` is holomorphic at `ε = 0`.** -/
theorem ladF_holo (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (α β : ℂ) (Pp Pm : ℝ) :
    ∃ B, DominatedHolo ladMu (fun ε q => ladF G α β Pp Pm x qm 0 ε q) B (1 / 4) := by
  obtain ⟨B, hB, hb⟩ := ladF_dom hG hL hx hq α β Pp Pm
  refine ⟨B, by norm_num, hB, fun ε _ => (measurable_ladF hG 0 ε).aestronglyMeasurable, ?_, ?_⟩
  · filter_upwards [ladMu_ae] with q hq'
    have h1 : ((q.2.1 * (1 - q.2.1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hq'.1.1 (sub_pos.2 hq'.1.2)).ne'
    have h2 : (q.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast hq'.2.ne'
    unfold ladF
    exact (((differentiable_id.neg.const_cpow (.inl h1)).mul (((differentiable_const (-2 : ℂ)).mul differentiable_id).const_cpow
      (.inl h2) |>.mul_const _)).const_mul _).differentiableOn
  · filter_upwards [hb] with q h ε hε
    exact h 0 ε ((abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le)

end DISFact.NonVac
