import DISFact.DimReg.SplitUVTerms
import DISFact.DimReg.SplitLebesgue

/-!
# [P4.h13.reg.b, step 2] The split continuation of an integrand of `l_T²` with bounded support

`F(‖v‖² + ρ²)` with `F` bounded and `F = 0` beyond some `B`. If every radial slice is `RadialAdmissible` ([P0.d8]),
the split continuation ([P0.d38]) at `Re s > 2` is the Lebesgue integral
`π^{s/2}/Γ(s/2) ∫₀^∞ t^{s/2−1} F(t) dt`.

The admissibility is a real condition. If `F` has a jump at the end `t₀` of its support, no slice through the
support is admissible and the split continuation is `0` (`splitDR_iso_of_jump`).
-/

namespace DISFact.DR

open Complex Filter Set Topology MeasureTheory

/-- **[P4.h13.reg.b.d1]** The integrand `F(l_T²)`. -/
noncomputable def isoInt (r : ℕ) (F : ℝ → ℂ) : DRIntegrand r := fun v ρ => F (‖v‖ ^ 2 + ρ ^ 2)

/-! ### A jump at the end of the support -/

/-- **[P4.h13.reg.b.n1]** The radial continuation of a function that is `0` on `(0, ∞)`. -/
theorem radialDRAny_of_eqOn_zero {f : ℝ → ℂ} (h : EqOn f (fun _ => 0) (Ioi 0)) (s : ℂ) :
    radialDRAny f s = 0 := by
  by_cases hf : Nonempty (RadialAdmissible f)
  · obtain ⟨A⟩ := hf
    obtain ⟨B⟩ := nonempty_radialAdmissible_zero
    rw [radialDRAny_eq A, radialDR_eq_of_eqOn A B h one_pos, ← radialDRAny_eq B, radialDRAny_zero]
  · unfold radialDRAny; rw [dite_eq_right hf]

/-- **[P4.h13.reg.b.n2] A jump at the end of the support makes the regulated value `0`.** If `F` vanishes beyond
`t₀` and, for `t₀ > 0`, is not continuous at `t₀`, every slice of `F(‖v‖² + ρ²)` is either zero or not admissible. -/
theorem splitDR_iso_of_jump {r : ℕ} {F : ℝ → ℂ} {t₀ : ℝ} (h0 : ∀ t, 0 < t → t₀ < t → F t = 0)
    (hd : 0 < t₀ → ¬ ContinuousAt F t₀) (s : ℂ) : splitDR r (isoInt r F) s = 0 := by
  have hT : ∀ s v, transverseDR s r (isoInt r F) v = 0 := by
    intro s v
    unfold transverseDR
    rcases lt_or_ge (‖v‖ ^ 2) t₀ with hv | hv
    · have hn : ¬ Nonempty (RadialAdmissible (isoInt r F v)) := by
        rintro ⟨A⟩
        apply hd ((sq_nonneg _).trans_lt hv)
        have hp : 0 < t₀ - ‖v‖ ^ 2 := sub_pos.2 hv
        have h1 : ContinuousAt (isoInt r F v) (Real.sqrt (t₀ - ‖v‖ ^ 2)) :=
          A.cont.continuousAt (Ioi_mem_nhds (Real.sqrt_pos.2 hp))
        have h2 : ContinuousAt (fun t : ℝ => isoInt r F v (Real.sqrt (t - ‖v‖ ^ 2))) t₀ :=
          ContinuousAt.comp (g := isoInt r F v) (f := fun t : ℝ => Real.sqrt (t - ‖v‖ ^ 2)) h1
            (by fun_prop)
        refine h2.congr ?_
        filter_upwards [Ioi_mem_nhds hv] with t ht
        rw [isoInt, Real.sq_sqrt (sub_nonneg.2 (mem_Ioi.1 ht).le)]
        congr 1; ring
      unfold radialDRAny
      rw [dite_eq_right hn, mul_zero]
    · rw [radialDRAny_of_eqOn_zero, mul_zero]
      intro ρ hρ
      have := pow_pos (mem_Ioi.1 hρ) 2
      exact h0 _ (by positivity) (by linarith)
  exact congrFun (eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitDR _ _)
    (fun z _ => (analyticAt_const (v := (0 : ℂ))).meromorphicNFAt)
    (splitDR_of_transverseDR_eq_zero hT).2) s

/-! ### The convergent case -/

variable {F : ℝ → ℂ} {B M : ℝ}

/-- **[P4.h13.reg.b.a1]** `c^{σ−1} F(c)` type integrals converge for `Re σ > 0`. -/
theorem integrableOn_cpow_mul_of_support (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) {σ : ℂ} (hσ : 0 < σ.re) {b : ℝ} (hb0 : 0 ≤ b) :
    IntegrableOn (fun c : ℝ => (c : ℂ) ^ (σ - 1) * F (b + c)) (Ioi 0) := by
  have hdom : IntegrableOn (fun c : ℝ => M * (Ioo (0 : ℝ) (|B| + 1)).indicator (fun c => c ^ (σ.re - 1)) c)
      (Ioi 0) := by
    refine ((integrable_indicator_iff measurableSet_Ioo).2 ?_).integrableOn.const_mul M
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by positivity)).2 (by linarith)
  refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun c hc => ?_)
  · exact ((measurable_ofReal.pow_const _).mul (hm.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  · have hc' : (0 : ℝ) < c := hc
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hc', sub_re, one_re]
    by_cases hB : c < |B| + 1
    · rw [indicator_of_mem (show c ∈ Ioo 0 (|B| + 1) from ⟨hc', hB⟩), mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _ (by linarith)) (Real.rpow_nonneg hc'.le _)
    · rw [hF _ (by linarith [le_abs_self B, not_lt.1 hB]), norm_zero, mul_zero,
        indicator_of_notMem (show c ∉ Ioo 0 (|B| + 1) from fun h => hB h.2), mul_zero]

/-- **[P4.h13.reg.b.a2]** `2 ∫₀^∞ ρ^{2σ−1} g(ρ²) dρ = ∫₀^∞ c^{σ−1} g(c) dc`. -/
theorem integral_sq_subst (g : ℝ → ℂ) (σ : ℂ) :
    2 * ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (2 * σ - 1) * g (ρ ^ 2) =
      ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * g c := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun c : ℝ => (c : ℂ) ^ (σ - 1) * g c) (p := 2) two_pos,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have h0 : (0 : ℝ) < ρ := hρ
  have hc : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : (((ρ ^ 2 : ℝ)) : ℂ) ^ (σ - 1) = (ρ : ℂ) ^ (2 * (σ - 1)) := by
    rw [← Real.rpow_two, ← cpow_mul_ofReal_nonneg h0.le]; norm_num
  rw [real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, h2,
    show 2 * σ - 1 = 2 * (σ - 1) + 1 by ring, cpow_add _ _ hc, cpow_one]
  push_cast; ring

/-- **[P4.h13.reg.b.a2i]** Integrability under the same substitution. -/
theorem integrableOn_sq_subst {g : ℝ → ℂ} {σ : ℂ}
    (h : IntegrableOn (fun c : ℝ => (c : ℂ) ^ (σ - 1) * g c) (Ioi 0)) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (2 * σ - 1) * g (ρ ^ 2)) (Ioi 0) := by
  have h' := ((integrableOn_Ioi_comp_rpow_iff (fun c : ℝ => (c : ℂ) ^ (σ - 1) * g c)
    (p := 2) two_ne_zero).2 h).const_mul (1 / 2 : ℂ)
  refine IntegrableOn.congr_fun h' (fun ρ hρ => ?_) measurableSet_Ioi
  have h0 : (0 : ℝ) < ρ := hρ
  have hc : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : (((ρ ^ 2 : ℝ)) : ℂ) ^ (σ - 1) = (ρ : ℂ) ^ (2 * (σ - 1)) := by
    rw [← Real.rpow_two, ← cpow_mul_ofReal_nonneg h0.le]; norm_num
  rw [real_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, h2,
    show 2 * σ - 1 = 2 * (σ - 1) + 1 by ring, cpow_add _ _ hc, cpow_one, abs_two]
  push_cast; ring

/-- **[P4.h13.reg.b.a3]** The two-dimensional convolution step:
`∫₀^∞ db ∫₀^∞ dc c^{σ−1} F(b + c) = σ⁻¹ ∫₀^∞ t^σ F(t) dt`, with both sides convergent. -/
theorem integral_shift_cpow (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) {σ : ℂ} (hσ : 0 < σ.re) :
    IntegrableOn (fun b : ℝ => ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c)) (Ioi 0) ∧
      ∫ b in Ioi (0 : ℝ), ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c) =
        σ⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ σ * F t := by
  set μ := (volume : Measure ℝ).restrict (Ioi 0) with hμ
  set K : ℝ := |B| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hBK : B < K := by linarith [le_abs_self B]
  set d1 : ℝ → ℝ := (Ioo (0 : ℝ) K).indicator fun _ => M with hd1
  set d2 : ℝ → ℝ := (Ioo (0 : ℝ) K).indicator fun c => c ^ (σ.re - 1) with hd2
  have i1 : Integrable d1 μ := by
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).2 ?_)
    exact integrableOn_const (by simp)
  have i2 : Integrable d2 μ := by
    refine Integrable.integrableOn ((integrable_indicator_iff measurableSet_Ioo).2 ?_)
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hK0).2 (by linarith)
  have hdom := i1.mul_prod i2
  have hpos : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hnn : ∀ c : ℝ, 0 < c → c < K → d2 c = c ^ (σ.re - 1) := fun c h1 h2 => indicator_of_mem (show c ∈ Ioo 0 K from ⟨h1, h2⟩) _
  have hM1 : ∀ c : ℝ, 0 < c → c < K → d1 c = M := fun c h1 h2 => indicator_of_mem (show c ∈ Ioo 0 K from ⟨h1, h2⟩) _
  have hd0 : ∀ a c : ℝ, 0 < a → 0 ≤ d1 a * d2 c := fun a c ha => by
    have hM : 0 ≤ M := (norm_nonneg _).trans (hb a ha)
    refine mul_nonneg (indicator_nonneg (fun _ _ => hM) _) (indicator_nonneg (fun x hx => ?_) _)
    exact Real.rpow_nonneg hx.1.le _
  -- the integrand in `(b, c)`
  have I1 : Integrable (Function.uncurry fun b c : ℝ => (c : ℂ) ^ (σ - 1) * F (b + c)) (μ.prod μ) := by
    refine hdom.mono' ?_ (hpos.mono fun p hp => ?_)
    · exact (((measurable_ofReal.comp measurable_snd).pow_const _).mul
        (hm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    · obtain ⟨p1, p2⟩ := hp
      dsimp only [Function.uncurry]
      by_cases h : p.1 + p.2 < K
      · rw [hnn _ p2 (by linarith), hM1 _ p1 (by linarith), norm_mul, norm_cpow_eq_rpow_re_of_pos p2,
          sub_re, one_re, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb _ (by linarith)) (Real.rpow_nonneg p2.le _)
      · rw [hF _ (by linarith), mul_zero, norm_zero]
        exact hd0 _ _ p1
  -- the integrand in `(t, c)`, `t = b + c`
  have I2 : Integrable (Function.uncurry fun c t : ℝ =>
      (Iio t).indicator (fun c : ℝ => (c : ℂ) ^ (σ - 1)) c * F t) (μ.prod μ) := by
    refine (hdom.swap).mono' ?_ (hpos.mono fun p hp => ?_)
    · have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
      have e : (Function.uncurry fun c t : ℝ => (Iio t).indicator (fun c : ℝ => (c : ℂ) ^ (σ - 1)) c * F t) =
          fun p => {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => (p.1 : ℂ) ^ (σ - 1)) p * F p.2 := by
        funext p; simp [Function.uncurry, indicator]
      rw [e]
      exact ((((measurable_ofReal.comp measurable_fst).pow_const _).indicator hset).mul
        (hm.comp measurable_snd)).aestronglyMeasurable
    · obtain ⟨p1, p2⟩ := hp
      change _ ≤ d1 p.2 * d2 p.1
      dsimp only [Function.uncurry]
      by_cases h : p.1 < p.2 ∧ p.2 < K
      · rw [indicator_of_mem (show p.1 ∈ Iio p.2 from h.1), hnn _ p1 (h.1.trans h.2), hM1 _ p2 h.2, norm_mul,
          norm_cpow_eq_rpow_re_of_pos p1, sub_re, one_re, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb _ p2) (Real.rpow_nonneg p1.le _)
      · refine le_of_eq_of_le ?_ (hd0 _ _ p2)
        rcases not_and_or.1 h with h | h
        · rw [indicator_of_notMem (show p.1 ∉ Iio p.2 from h), zero_mul, norm_zero]
        · rw [hF _ (by linarith), mul_zero, norm_zero]
  refine ⟨I1.integral_prod_left, ?_⟩
  rw [integral_integral_swap I1]
  have hin : ∀ c ∈ Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c) =
      ∫ t in Ioi (0 : ℝ), (Iio t).indicator (fun c : ℝ => (c : ℂ) ^ (σ - 1)) c * F t := by
    intro c hc
    have hc0 : (0 : ℝ) < c := hc
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume) ((Ioi (0 : ℝ)).indicator fun t =>
        (Iio t).indicator (fun c : ℝ => (c : ℂ) ^ (σ - 1)) c * F t) c]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    by_cases h : 0 < b
    · rw [indicator_of_mem (show b ∈ Ioi 0 from h), indicator_of_mem (show b + c ∈ Ioi 0 from add_pos h hc0),
        indicator_of_mem (show c ∈ Iio (b + c) from by simpa using h)]
    · rw [indicator_of_notMem (show b ∉ Ioi 0 from h)]
      by_cases h2 : 0 < b + c
      · rw [indicator_of_mem (show b + c ∈ Ioi 0 from h2),
          indicator_of_notMem (show c ∉ Iio (b + c) from by simpa using not_lt.1 h), zero_mul]
      · rw [indicator_of_notMem (show b + c ∉ Ioi 0 from h2)]
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_integral_swap I2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  rw [integral_mul_const, ← mul_assoc]
  congr 1
  have e : ∫ c in Ioi (0 : ℝ), (Iio t).indicator (fun c : ℝ => (c : ℂ) ^ (σ - 1)) c =
      ∫ c in (0 : ℝ)..t, (c : ℂ) ^ (σ - 1) := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le ht0.le,
      integral_Ioc_eq_integral_Ioo]
  rw [e, integral_cpow (Or.inl (by simp; linarith)), sub_add_cancel, ofReal_zero, zero_cpow hσ0, sub_zero]
  field_simp

/-- **[P4.h13.reg.b.a4]** The regulated value `π^{s/2}/Γ(s/2) ∫₀^∞ t^{s/2−1} F(t) dt`. -/
noncomputable def isoValue (F : ℝ → ℂ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) * F t

/-- **[P4.h13.reg.b.a5]** The transverse continuation at `Re s > 2`. -/
theorem transverseDR_iso (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) (hadm : ∀ a, 0 ≤ a → Nonempty (RadialAdmissible fun ρ : ℝ => F (a + ρ ^ 2)))
    {s : ℂ} (hs : 2 < s.re) (v : EuclideanSpace ℝ (Fin 2)) :
    transverseDR s 2 (isoInt 2 F) v = sphereArea (s - 2) * (1 / 2) *
      ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (s / 2 - 1 - 1) * F (‖v‖ ^ 2 + c) := by
  obtain ⟨A⟩ := hadm (‖v‖ ^ 2) (by positivity)
  have hσ : 0 < (s / 2 - 1).re := by
    rw [sub_re, one_re, show s / 2 = ((1 / 2 : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]; linarith
  have e : s - (2 : ℕ) = 2 * (s / 2 - 1) := by push_cast; ring
  have hI := integrableOn_sq_subst (integrableOn_cpow_mul_of_support hF hb hm hσ (sq_nonneg ‖v‖))
  unfold transverseDR
  rw [show isoInt 2 F v = fun ρ : ℝ => F (‖v‖ ^ 2 + ρ ^ 2) from rfl, radialDRAny_eq A,
    radialDR_eq_radialIntegral A one_pos (by rw [e]; exact hI), radialIntegral, e,
    ← integral_sq_subst (fun c => F (‖v‖ ^ 2 + c)), ← e]
  push_cast; ring

/-- **[P4.h13.reg.b.a6]** The full parallel integral at `Re s > 2`. -/
theorem integral_transverseDR_iso (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) (hadm : ∀ a, 0 ≤ a → Nonempty (RadialAdmissible fun ρ : ℝ => F (a + ρ ^ 2)))
    {s : ℂ} (hs : 2 < s.re) :
    Integrable (transverseDR s 2 (isoInt 2 F)) ∧ ∫ v, transverseDR s 2 (isoInt 2 F) v = isoValue F s := by
  have hσ : 0 < (s / 2 - 1).re := by
    rw [sub_re, one_re, show s / 2 = ((1 / 2 : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]; linarith
  obtain ⟨i1, i2⟩ := integral_shift_cpow hF hb hm hσ
  set σ : ℂ := s / 2 - 1 with hσd
  set J : ℝ → ℂ := fun b => ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c) with hJ
  have hT : transverseDR s 2 (isoInt 2 F) = fun v => sphereArea (s - 2) * (1 / 2) * J (‖v‖ ^ 2) :=
    funext fun v => transverseDR_iso hF hb hm hadm hs v
  have e1 : ∀ t : ℝ, (t : ℂ) ^ ((1 : ℂ) - 1) = 1 := fun t => by rw [sub_self, cpow_zero]
  have hJ1 : IntegrableOn (fun c : ℝ => (c : ℂ) ^ ((1 : ℂ) - 1) * J c) (Ioi 0) := by
    simpa only [e1, one_mul] using i1
  have hJ2 := integrableOn_sq_subst hJ1
  have e2 : ((2 : ℕ) : ℂ) - 1 = 2 * 1 - 1 := by norm_num
  rw [hT]
  constructor
  · refine Integrable.const_mul ?_ _
    exact integrable_fun_norm_of one_le_two (g := fun t => J (t ^ 2)) (by rw [e2]; exact hJ2)
  · have hs2 := integral_sq_subst J 1
    simp only [e1, one_mul] at hs2
    rw [integral_const_mul, integral_fun_norm_eq 2 one_le_two (fun t => J (t ^ 2)), radialIntegral, e2,
      eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans hs2), i2, isoValue, sphereArea, sphereArea,
      show (s - 2) / 2 = σ by rw [hσd]; ring, show s / 2 = σ + 1 by rw [hσd]; ring,
      add_sub_cancel_right, Gamma_add_one σ (fun h => by simp [h] at hσ),
      cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero), cpow_one]
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    have hG := Gamma_ne_zero_of_re_pos hσ
    have : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
    rw [this, cpow_one, Gamma_one]
    field_simp

/-- **[P4.h13.reg.b.a8] The convergent transverse integral [P0.d43] of `F(l_T²)`** with `F` bounded and `F = 0` beyond
`B`: at `Re s > 2` it is the Lebesgue integral. No condition on the radial slices. -/
theorem lebesgueDR_iso (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) {s : ℂ} (hs : 2 < s.re) : lebesgueDR s 2 (isoInt 2 F) = isoValue F s := by
  have hσ : 0 < (s / 2 - 1).re := by
    rw [sub_re, one_re, show s / 2 = ((1 / 2 : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]; linarith
  obtain ⟨-, i2⟩ := integral_shift_cpow hF hb hm hσ
  set σ : ℂ := s / 2 - 1 with hσd
  set J : ℝ → ℂ := fun b => ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c) with hJ
  have e : s - (2 : ℕ) = 2 * σ := by rw [hσd]; push_cast; ring
  have hT : (fun v => sphereArea (s - (2 : ℕ)) * radialIntegral (s - (2 : ℕ)) (isoInt 2 F v)) =
      fun v => sphereArea (s - (2 : ℕ)) * (1 / 2) * J (‖v‖ ^ 2) := by
    funext v
    rw [show isoInt 2 F v = fun ρ : ℝ => F (‖v‖ ^ 2 + ρ ^ 2) from rfl, radialIntegral, e, hJ]
    dsimp only
    rw [← integral_sq_subst (fun c => F (‖v‖ ^ 2 + c)) σ]
    ring
  have e1 : ∀ t : ℝ, (t : ℂ) ^ ((1 : ℂ) - 1) = 1 := fun t => by rw [sub_self, cpow_zero]
  have e2 : ((2 : ℕ) : ℂ) - 1 = 2 * 1 - 1 := by norm_num
  have hs2 := integral_sq_subst J 1
  simp only [e1, one_mul] at hs2
  unfold lebesgueDR
  rw [hT, integral_const_mul, integral_fun_norm_eq 2 one_le_two (fun t => J (t ^ 2)), radialIntegral, e2,
    eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans hs2), i2, isoValue, sphereArea, sphereArea,
    show (s - (2 : ℕ)) / 2 = σ by rw [hσd]; push_cast; ring, show s / 2 = σ + 1 by rw [hσd]; ring,
    add_sub_cancel_right, Gamma_add_one σ (fun h => by simp [h] at hσ),
    cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero), cpow_one]
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hG := Gamma_ne_zero_of_re_pos hσ
  have : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [this, cpow_one, Gamma_one]
  field_simp

/-- **[P4.h13.reg.b.a7]** The value is holomorphic for `Re s > 0`. -/
theorem analyticAt_isoValue (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (isoValue F) s := by
  have hloc : LocallyIntegrableOn F (Ioi 0) := by
    refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun k hk hkc => ?_
    refine Measure.integrableOn_of_bounded (M := M) hkc.measure_lt_top.ne hm.aestronglyMeasurable ?_
    exact (ae_restrict_mem hkc.measurableSet).mono fun t ht => hb t (hk ht)
  have hre : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by
    rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, re_ofReal_mul]; ring
  have hd : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (fun z => mellin F (z / 2)) z := by
    intro z hz
    refine DifferentiableAt.comp (g := mellin F) (f := fun z : ℂ => z / 2) z ?_ (by fun_prop)
    refine mellin_differentiableAt_of_isBigO_rpow (a := (z / 2).re + 1) (b := 0) hloc ?_ (by linarith) ?_
      (by rw [hre]; linarith)
    · refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop B] with t ht
      rw [hF t ht]; simp
    · refine Asymptotics.IsBigO.of_bound M ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using hb t ht
  have ha : AnalyticAt ℂ (fun z => mellin F (z / 2)) s := by
    refine (DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      (fun z hz => (hd z hz).differentiableWithinAt)
      ((isOpen_lt continuous_const continuous_re).mem_nhds hs))
  have hG : AnalyticAt ℂ (fun z => (Real.pi : ℂ) ^ (z / 2) / Gamma (z / 2)) s := by
    refine ((analyticAt_const (v := (1 / 2 : ℂ))).mul (analyticAt_sphereArea s)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, sphereArea]; ring
  refine (hG.mul ha).congr (Eventually.of_forall fun z => ?_)
  simp only [isoValue, mellin, smul_eq_mul, Pi.mul_apply]

/-- **[P4.h13.reg.b.a] The split continuation of `F(l_T²)`** with `F` bounded, `F = 0` beyond `B`, and every
radial slice admissible: at `Re s > 2` it is the Lebesgue integral. -/
theorem splitDR_iso (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M)
    (hm : Measurable F) (hadm : ∀ a, 0 ≤ a → Nonempty (RadialAdmissible fun ρ : ℝ => F (a + ρ ^ 2)))
    {s : ℂ} (hs : 2 < s.re) : splitDR 2 (isoInt 2 F) s = isoValue F s := by
  set R₁ : ℝ := |B| + 1 with hR₁
  have hR0 : 0 < R₁ := by positivity
  have hout : ∀ R, R₁ ≤ R → ∀ z : ℂ, ∀ v ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ,
      transverseDR z 2 (isoInt 2 F) v = 0 := by
    intro R hR z v hv
    have hv' : R ≤ ‖v‖ := by simpa using hv
    have hB : B ≤ ‖v‖ ^ 2 := by nlinarith [le_abs_self B, abs_nonneg B]
    unfold transverseDR
    rw [radialDRAny_of_eqOn_zero, mul_zero]
    intro ρ _
    exact hF _ (by nlinarith [sq_nonneg ρ])
  have houtI : ∀ R, R₁ ≤ R → ∀ z : ℂ,
      IntegrableOn (transverseDR z 2 (isoInt 2 F)) (Metric.ball 0 R)ᶜ ∧
        pieceIntegral 2 (isoInt 2 F) (Metric.ball 0 R)ᶜ z = 0 := fun R hR z =>
    ⟨integrableOn_zero.congr_fun (fun v hv => (hout R hR z v hv).symm)
      Metric.isOpen_ball.measurableSet.compl,
      setIntegral_eq_zero_of_forall_eq_zero (hout R hR z)⟩
  have hinI : ∀ R, R₁ ≤ R → ∀ z : ℂ, 2 < z.re →
      IntegrableOn (transverseDR z 2 (isoInt 2 F)) (Metric.ball 0 R) ∧
        isoValue F z = pieceIntegral 2 (isoInt 2 F) (Metric.ball 0 R) z := by
    intro R hR z hz
    obtain ⟨h1, h2⟩ := integral_transverseDR_iso hF hb hm hadm hz
    refine ⟨h1.integrableOn, ?_⟩
    have h3 := integral_add_compl (μ := volume)
      (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := R)).measurableSet h1
    have h4 := (houtI R hR z).2
    unfold pieceIntegral at h4 ⊢
    rw [← h2, ← h3, h4, add_zero]
  -- the continuation of the ball piece to all `s`
  set G : ℂ → ℂ := fun z => sphereArea z * radialDRAny (fun ρ : ℝ => F (0 + ρ ^ 2)) z with hGd
  have hGm : MeromorphicOn G univ := meromorphicOn_sphereArea_mul_radialDRAny _
  have hGv : ∀ z : ℂ, 0 < z.re → G z = isoValue F z := by
    intro z hz
    obtain ⟨A⟩ := hadm 0 le_rfl
    have hz2 : 0 < (z / 2).re := by
      rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, re_ofReal_mul]; linarith
    have hI := integrableOn_sq_subst (integrableOn_cpow_mul_of_support hF hb hm hz2 le_rfl)
    have hq := integral_sq_subst (fun c => F (0 + c)) (z / 2)
    rw [show 2 * (z / 2) - 1 = z - 1 by ring] at hI hq
    simp only [hGd]
    rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos hI, radialIntegral, isoValue]
    simp only [zero_add] at hq ⊢
    rw [← hq, sphereArea]; ring
  have hhalf : rightHalf 2 ∈ codiscreteWithin (rightHalf 2) := by simp
  obtain ⟨hst, -⟩ := splitDR_of_pieces (r := 2) (f := isoInt 2 F) hR0 (K := G) fun R hR =>
    ⟨G, 0, ⟨2, hGm, by
        filter_upwards [hhalf] with z hz
        have hz' : 2 < z.re := hz
        exact ⟨(hinI R hR z hz').1, (hGv z (by linarith)).trans (hinI R hR z hz').2⟩⟩,
      ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall fun z =>
        ⟨(houtI R hR z).1, (houtI R hR z).2.symm⟩⟩,
      Eventually.of_forall fun z => by simp⟩
  have hUV0 : pieceIntegral 2 (isoInt 2 F) (Metric.ball 0 R₁)ᶜ = fun _ => 0 :=
    funext fun z => (houtI R₁ le_rfl z).2
  have hIRa : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ (pieceIntegral 2 (isoInt 2 F) (Metric.ball 0 R₁)) z := by
    intro z hz
    refine (analyticAt_isoValue hF hb hm (by linarith : 0 < z.re)).congr ?_
    filter_upwards [(isOpen_rightHalf 2).mem_nhds hz] with w hw
    exact (hinI R₁ le_rfl w hw).2
  rw [splitDR_apply_of_meromorphicOn hst (σ₁ := 2) (σ₂ := s.re + 1) hs (by linarith)
    (fun z hz => (hIRa z hz).meromorphicAt) (by rw [hUV0]; exact fun z _ => MeromorphicAt.const 0 z)
    (hIRa s hs) (by rw [hUV0]; exact analyticAt_const), (houtI R₁ le_rfl s).2, add_zero,
    ← (hinI R₁ le_rfl s hs).2]

end DISFact.DR
