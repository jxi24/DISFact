import DISFact.Assembly.UVCatEarsCauchyHolder

/-!
# [R.15a.3.E.h2y17] Hölder functions with power decay (N1c-η, abstract part of rung e3)

`HolderDecay S K α N`: `S` is bounded by `K (1 + |w|)^{−N}` and Hölder of exponent `α` with the same
weight, the form H3 `decay` + `holder` give for the target factor in one minus component. The class
is closed under partial integration over another minus component and under multiplication by
polynomials (losing one power of decay per degree), and gives the hypotheses of [R.15a.3.E.h2y15q]
and [R.15a.3.E.h2y15t] when `N > 1`.
-/

namespace DISFact.CauchyHolder

open Complex Filter Topology MeasureTheory

/-- **[R.15a.3.E.h2y17a] Weight** `(1 + |w|)^{−N}`. -/
noncomputable def wt (N w : ℝ) : ℝ := (1 + |w|) ^ (-N)

/-- **[R.15a.3.E.h2y17b]** The weight is nonnegative. -/
theorem wt_nonneg (N w : ℝ) : 0 ≤ wt N w := Real.rpow_nonneg (by positivity) _

/-- **[R.15a.3.E.h2y17c]** The weight is at most `1` for `N ≥ 0`. -/
theorem wt_le_one {N : ℝ} (hN : 0 ≤ N) (w : ℝ) : wt N w ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w]) (by linarith)

/-- **[R.15a.3.E.h2y17d]** The weight is integrable for `N > 1`. -/
theorem integrable_wt {N : ℝ} (hN : 1 < N) : Integrable (wt N) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := N) (by simpa using hN)
  have h' : Integrable fun w : ℝ => (1 + |w|) ^ (-N) := by simpa only [Real.norm_eq_abs] using h
  exact h'

/-- **[R.15a.3.E.h2y17e]** `(1 + |w|) · wt N w = wt (N − 1) w`. -/
theorem one_add_mul_wt (N w : ℝ) : (1 + |w|) * wt N w = wt (N - 1) w := by
  have h : (0 : ℝ) < 1 + |w| := by positivity
  rw [wt, wt, show -(N - 1) = 1 + -N by ring, Real.rpow_add h, Real.rpow_one]

/-- **[R.15a.3.E.h2y17f] Hölder functions with power decay.** -/
structure HolderDecay (S : ℝ → ℂ) (K α N : ℝ) : Prop where
  /-- size -/
  size : ∀ w, ‖S w‖ ≤ K * wt N w
  /-- local Hölder bound with weight -/
  hold : ∀ w v, |w - v| ≤ 1 → ‖S w - S v‖ ≤ K * |w - v| ^ α * (wt N w + wt N v)

namespace HolderDecay

variable {S S' : ℝ → ℂ} {K K' α N : ℝ}

/-- **[R.15a.3.E.h2y17g]** `K ≥ 0`. -/
theorem nonneg (h : HolderDecay S K α N) : 0 ≤ K := by
  have h0 := (norm_nonneg _).trans (h.size 0)
  simpa [wt] using h0

/-- **[R.15a.3.E.h2y17h]** The Hölder bound without the restriction `|w − v| ≤ 1`. -/
theorem hold' (h : HolderDecay S K α N) (hα : 0 < α) (w v : ℝ) :
    ‖S w - S v‖ ≤ K * |w - v| ^ α * (wt N w + wt N v) := by
  rcases le_total |w - v| 1 with h1 | h1
  · exact h.hold w v h1
  · have h2 : K * 1 ≤ K * |w - v| ^ α :=
      mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 hα.le) h.nonneg
    calc _ ≤ K * wt N w + K * wt N v := (norm_sub_le _ _).trans (add_le_add (h.size w) (h.size v))
      _ = K * 1 * (wt N w + wt N v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (add_nonneg (wt_nonneg _ _) (wt_nonneg _ _))

/-- **[R.15a.3.E.h2y17i]** Unweighted Hölder bound. -/
theorem hold_unif (h : HolderDecay S K α N) (hα : 0 < α) (hN : 0 ≤ N) (w v : ℝ) :
    ‖S w - S v‖ ≤ 2 * K * |w - v| ^ α := by
  refine (h.hold' hα w v).trans ?_
  have h1 := mul_nonneg h.nonneg (Real.rpow_nonneg (abs_nonneg (w - v)) α)
  nlinarith [wt_le_one hN w, wt_le_one hN v]

/-- **[R.15a.3.E.h2y17j]** Continuity. -/
theorem continuous (h : HolderDecay S K α N) (hα : 0 < α) (hN : 0 ≤ N) : Continuous S := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun w : ℝ => 2 * K * |w - v| ^ α :=
    continuous_const.mul ((by fun_prop : Continuous fun w : ℝ => |w - v|).rpow_const
      fun _ => Or.inr hα.le)
  have h0 := hc.tendsto v
  simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => h.hold_unif hα hN w v) h0

/-- **[R.15a.3.E.h2y17k]** Integrability for `N > 1`. -/
theorem integrable (h : HolderDecay S K α N) (hα : 0 < α) (hN : 1 < N) : Integrable S :=
  ((integrable_wt hN).const_mul K).mono' (h.continuous hα (by linarith)).aestronglyMeasurable
    (Eventually.of_forall h.size)

/-- **[R.15a.3.E.h2y17l]** `L¹` Hölder bound for translates. -/
theorem integral_shift_le (h : HolderDecay S K α N) (hα : 0 < α) (hN : 1 < N) (a a' : ℝ) :
    ∫ w, ‖S (a + w) - S (a' + w)‖ ≤ K * (2 * ∫ w, wt N w) * |a - a'| ^ α := by
  have i1 := (integrable_wt hN).comp_add_left a
  have i2 := (integrable_wt hN).comp_add_left a'
  have iS := h.integrable hα hN
  calc _ ≤ ∫ w, K * |a - a'| ^ α * (wt N (a + w) + wt N (a' + w)) := by
        refine integral_mono ((iS.comp_add_left a).sub (iS.comp_add_left a')).norm
          ((i1.add i2).const_mul _) fun w => ?_
        have := h.hold' hα (a + w) (a' + w)
        rwa [add_sub_add_right_eq_sub] at this
    _ = _ := by
        rw [integral_const_mul, integral_add i1 i2, integral_add_left_eq_self,
          integral_add_left_eq_self]
        ring

/-- **[R.15a.3.E.h2y17m]** Sum. -/
theorem add (h : HolderDecay S K α N) (h' : HolderDecay S' K' α N) :
    HolderDecay (fun w => S w + S' w) (K + K') α N where
  size w := (norm_add_le _ _).trans ((add_le_add (h.size w) (h'.size w)).trans_eq (by ring))
  hold w v hv := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (h.hold w v hv) (h'.hold w v hv)).trans_eq (by ring))

/-- **[R.15a.3.E.h2y17n]** Constant multiple. -/
theorem const_mul (h : HolderDecay S K α N) (c : ℂ) :
    HolderDecay (fun w => c * S w) (‖c‖ * K) α N where
  size w := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.size w) (norm_nonneg _)
  hold w v hv := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (h.hold w v hv) (norm_nonneg _)).trans_eq (by ring)

/-- **[R.15a.3.E.h2y17o]** Weaker decay. -/
theorem mono (h : HolderDecay S K α N) {M : ℝ} (hM : M ≤ N) : HolderDecay S K α M := by
  have hw : ∀ w, wt N w ≤ wt M w := fun w =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w]) (by linarith)
  refine ⟨fun w => (h.size w).trans (mul_le_mul_of_nonneg_left (hw w) h.nonneg), fun w v hv =>
    (h.hold w v hv).trans (mul_le_mul_of_nonneg_left (add_le_add (hw w) (hw v))
      (mul_nonneg h.nonneg (Real.rpow_nonneg (abs_nonneg _) _)))⟩

/-- **[R.15a.3.E.h2y17p]** Multiplication by `w` costs one power of decay (`0 < α ≤ 1`). -/
theorem id_mul (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) :
    HolderDecay (fun w => (w : ℂ) * S w) (2 * K) α (N - 1) where
  size w := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← one_add_mul_wt]
    have h1 := h.size w
    have h2 := mul_nonneg h.nonneg (wt_nonneg N w)
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg w)
    nlinarith [abs_nonneg w, mul_nonneg (abs_nonneg w) h2]
  hold w v hv := by
    have e : (w : ℂ) * S w - (v : ℂ) * S v = (w : ℂ) * (S w - S v) + ((w - v : ℝ) : ℂ) * S v := by
      push_cast; ring
    have hd0 := abs_nonneg (w - v)
    have hd : |w - v| ≤ |w - v| ^ α := by
      rcases hd0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hα.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge h0 hv hα1
    have hD := Real.rpow_nonneg hd0 α
    have hwv : |w| ≤ 1 + |v| := by
      have := abs_add_le (w - v) v
      rw [sub_add_cancel] at this
      linarith
    have gw := wt_nonneg N w
    have gv := wt_nonneg N v
    have hK := h.nonneg
    have b1 : |w| * (wt N w + wt N v) ≤ wt (N - 1) w + wt (N - 1) v := by
      rw [← one_add_mul_wt N w, ← one_add_mul_wt N v]
      nlinarith [mul_le_mul_of_nonneg_right hwv gv]
    have b2 : wt N v ≤ wt (N - 1) w + wt (N - 1) v := by
      rw [← one_add_mul_wt N v]
      nlinarith [wt_nonneg (N - 1) w, mul_nonneg (abs_nonneg v) gv]
    have hKD := mul_nonneg hK hD
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ |w| * (K * |w - v| ^ α * (wt N w + wt N v)) + |w - v| ^ α * (K * wt N v) :=
          add_le_add (mul_le_mul_of_nonneg_left (h.hold w v hv) (abs_nonneg _))
            (mul_le_mul hd (h.size v) (norm_nonneg _) hD)
      _ = K * |w - v| ^ α * (|w| * (wt N w + wt N v)) + K * |w - v| ^ α * wt N v := by ring
      _ ≤ K * |w - v| ^ α * (wt (N - 1) w + wt (N - 1) v) +
          K * |w - v| ^ α * (wt (N - 1) w + wt (N - 1) v) :=
          add_le_add (mul_le_mul_of_nonneg_left b1 hKD) (mul_le_mul_of_nonneg_left b2 hKD)
      _ = _ := by ring

/-- **[R.15a.3.E.h2y17q]** Multiplication by a quadratic polynomial costs two powers of decay. -/
theorem quad_mul (h : HolderDecay S K α N) (hα : 0 < α) (hα1 : α ≤ 1) (c₀ c₁ c₂ : ℂ) :
    HolderDecay (fun w => (c₀ + c₁ * w + c₂ * w ^ 2) * S w)
      ((‖c₀‖ + 2 * ‖c₁‖ + 4 * ‖c₂‖) * K) α (N - 2) := by
  have h1 := h.id_mul hα hα1
  have h2 := h1.id_mul hα hα1
  have h2' : HolderDecay (fun w => (w : ℂ) * ((w : ℂ) * S w)) (2 * (2 * K)) α (N - 2) := by
    rwa [show N - 1 - 1 = N - 2 by ring] at h2
  have := (((h.mono (by linarith : N - 2 ≤ N)).const_mul c₀).add
    ((h1.mono (by linarith : N - 2 ≤ N - 1)).const_mul c₁)).add (h2'.const_mul c₂)
  convert this using 1
  · funext w; ring
  · ring

/-- **[R.15a.3.E.h2y17r] Partial integration** over a second variable with an integrable weight `g`
(the `k'⁻` integral of the target factor). -/
theorem integral_right {F : ℝ → ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (hm : ∀ w, AEStronglyMeasurable (F w)) (hs : ∀ w x, ‖F w x‖ ≤ K * wt N w * g x)
    (hh : ∀ w v x, |w - v| ≤ 1 → ‖F w x - F v x‖ ≤ K * |w - v| ^ α * (wt N w + wt N v) * g x) :
    HolderDecay (fun w => ∫ x, F w x) (K * ∫ x, g x) α N where
  size w := by
    refine (norm_integral_le_of_norm_le (hg.const_mul (K * wt N w))
      (Eventually.of_forall (hs w))).trans_eq ?_
    rw [integral_const_mul]
    ring
  hold w v hv := by
    have hi : ∀ w, Integrable (F w) := fun w =>
      (hg.const_mul (K * wt N w)).mono' (hm w) (Eventually.of_forall (hs w))
    rw [← integral_sub (hi w) (hi v)]
    refine (norm_integral_le_of_norm_le (hg.const_mul (K * |w - v| ^ α * (wt N w + wt N v)))
      (Eventually.of_forall fun x => hh w v x hv)).trans_eq ?_
    rw [integral_const_mul]
    ring

/-- **[R.15a.3.E.h2y17s] `η → 0⁺` limit** of the Cauchy integral with pole at `a` (`N > 1`). -/
theorem tendsto_cauchyInt (h : HolderDecay S K α N) (hα : 0 < α) (hN : 1 < N) (a : ℝ) :
    Tendsto (cauchyInt fun w => S (a + w)) (𝓝[>] 0) (𝓝 (cauchyLim fun w => S (a + w))) := by
  refine CauchyHolder.tendsto_cauchyInt ((h.integrable hα hN).comp_add_left a) (K := 2 * K) hα
    fun w _ => ?_
  have := h.hold_unif hα (by linarith) (a + w) (a + 0)
  rwa [add_sub_add_left_eq_sub, sub_zero] at this

/-- **[R.15a.3.E.h2y17t] Uniform bound** of the Cauchy integral, in `η > 0` and in the pole `a`. -/
theorem norm_cauchyInt_le (h : HolderDecay S K α N) (hα : 0 < α) (hN : 1 < N) (a : ℝ) {η : ℝ}
    (hη : 0 < η) : ‖cauchyInt (fun w => S (a + w)) η‖ ≤
      K * (2 * holderConst α + Real.pi + ∫ w, wt N w) := by
  have iS := h.integrable hα hN
  have b := CauchyHolder.norm_cauchyInt_le (iS.comp_add_left a) (K := 2 * K) hα (fun w _ => by
    have := h.hold_unif hα (by linarith) (a + w) (a + 0)
    rwa [add_sub_add_left_eq_sub, sub_zero] at this) hη
  have b1 : ‖S (a + 0)‖ ≤ K :=
    (h.size _).trans (mul_le_of_le_one_right h.nonneg (wt_le_one (by linarith) _))
  have b2 : ∫ w, ‖S (a + w)‖ ≤ K * ∫ w, wt N w := by
    rw [integral_add_left_eq_self (fun w => ‖S w‖) a, ← integral_const_mul]
    exact integral_mono iS.norm ((integrable_wt hN).const_mul K) h.size
  have b3 := mul_le_mul_of_nonneg_left b1 Real.pi_pos.le
  refine b.trans ((add_le_add (add_le_add le_rfl b3) b2).trans_eq ?_)
  ring

/-- **[R.15a.3.E.h2y17u] Hölder dependence on the pole**, exponent `α/2`, uniform in `η > 0`. -/
theorem norm_cauchyInt_sub_le (h : HolderDecay S K α N) (hα : 0 < α) (hN : 1 < N) {a a' : ℝ}
    (haa : |a - a'| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ‖cauchyInt (fun w => S (a + w)) η - cauchyInt (fun w => S (a' + w)) η‖ ≤
      K * (2 + 2 * ∫ w, wt N w) * (2 * holderConst (α / 2) + Real.pi + 1) * |a - a'| ^ (α / 2) := by
  have hI : 0 ≤ ∫ w, wt N w := integral_nonneg (wt_nonneg N)
  have hK := h.nonneg
  have hKI := mul_nonneg hK hI
  refine norm_cauchyInt_shift_sub_le (h.integrable hα hN) (by positivity) hα (fun w v => ?_) haa ?_ hη
  · refine (h.hold_unif hα (by linarith) w v).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
    nlinarith
  · refine (h.integral_shift_le hα hN a a').trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
    nlinarith

end HolderDecay

end DISFact.CauchyHolder
