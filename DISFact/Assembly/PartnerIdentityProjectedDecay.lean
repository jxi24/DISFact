import DISFact.Assembly.PartnerIdentityIntegrable

/-!
# Integrability of the projected `ctCurrent` value: the analytic part ([R.15a.3.p2j], B61 step 3)

The value [GE.E29] of `T_{0}Γ` of a `ctCurrent` handbag at the light-front variables `(p, v)` of
the cut line is `|slope| · G(m, v)` with `m = ‖v‖²/(2p) + c` the minus component of the projected
leg `k̂ = ⟨−q⁺, m, v⟩` and `|slope| = |∂m/∂p|`. For fixed `v ≠ 0` the map `p ↦ m` is injective on
`p > 0` and on `p < 0` with Jacobian `|slope|`, so the `p`-integral is at most twice the
`m`-integral ([R.15a.3.p2j.h244]). [H3] `decay` at `N = 2` dominates `G(m, v)` by
`(1 + (a m)²)⁻¹ (1 + ‖v/M‖²)^{−2}` ([R.15a.3.p2j.h246]), a product of integrable functions, and
Tonelli gives the integrability ([R.15a.3.p2j.h245], [R.15a.3.p2j.h247]).
-/

namespace DISFact

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology Set
open scoped ENNReal

/-- **[R.15a.3.p2j.h244] One slice of the change of variables `p ↦ m = w/p + c`**: for `w > 0`
the Jacobian-weighted integral over `p ∈ ℝ` is at most twice the integral over `m`
(the two branches `p > 0`, `p < 0`; `p = 0` is null). -/
theorem lintegral_abs_deriv_inv_le (w c : ℝ) (hw : 0 < w) (g : ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c) ≤ 2 * ∫⁻ m, g m := by
  have key : ∀ s : Set ℝ, MeasurableSet s → (∀ p ∈ s, p ≠ 0) →
      ∫⁻ p in s, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c) ≤ ∫⁻ m, g m := by
    intro s hs h0
    rw [← lintegral_image_eq_lintegral_abs_deriv_mul hs (f := fun p => w * p⁻¹ + c)
      (fun p hp => (((hasDerivAt_inv (h0 p hp)).const_mul w).add_const c).hasDerivWithinAt)
      (fun a _ b _ h => by simpa [hw.ne'] using h)]
    exact setLIntegral_le_lintegral _ _
  calc ∫⁻ p : ℝ, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c)
      = (∫⁻ p in Ioi 0, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c)) +
          ∫⁻ p in (Ioi 0)ᶜ, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c) :=
        (lintegral_add_compl _ measurableSet_Ioi).symm
    _ = (∫⁻ p in Ioi 0, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c)) +
          ∫⁻ p in Iio 0, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c) := by
        rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
    _ ≤ (∫⁻ m, g m) + ∫⁻ m, g m :=
        add_le_add (key _ measurableSet_Ioi fun p hp => (mem_Ioi.1 hp).ne')
          (key _ measurableSet_Iio fun p hp => (mem_Iio.1 hp).ne)
    _ = 2 * ∫⁻ m, g m := (two_mul _).symm

/-- **[R.15a.3.p2j.h245] Integrability of a slope-weighted slice family**: if `G` is measurable
and `‖G m v‖ ≤ C D(m) E(v)` with `D`, `E` measurable and integrable, then
`(p, v) ↦ |∂m/∂p| · G(m, v)`, `m = (‖v‖²/2) p⁻¹ + c`, is integrable on `ℝ × ℝ²`. -/
theorem integrable_slope_slice {G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hGm : Measurable (Function.uncurry G)) {D : ℝ → ℝ} {E : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hDm : Measurable D) (hEm : Measurable E) (hD : Integrable D) (hE : Integrable E) {C : ℝ}
    (hG : ∀ m v, ‖G m v‖ ≤ C * D m * E v) (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) * G (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2) := by
  set H : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| * (|C| * |E p.2| * |D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c)|)
    with hHdef
  have hfm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c := by fun_prop
  have hHm : Measurable H := by
    have m1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        ‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹) := by fun_prop
    refine Measurable.mul (continuous_abs.measurable.comp m1)
      (Measurable.mul (measurable_const.mul (continuous_abs.measurable.comp
        (hEm.comp measurable_snd))) (continuous_abs.measurable.comp (hDm.comp hfm)))
  have hGc : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      G (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2 :=
    hGm.comp (hfm.prodMk measurable_snd)
  have hH0 : ∀ p, 0 ≤ H p := fun p => by positivity
  have hHi : Integrable H := by
    refine ⟨hHm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hH0)).2 ?_⟩
    have e : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (H p) =
        ENNReal.ofReal (|C| * |E p.2|) * (ENNReal.ofReal |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| *
          ENNReal.ofReal |D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c)|) := fun p => by
      rw [hHdef, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (by positivity)]
      ring
    simp_rw [e]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
    have hin : ∀ v : EuclideanSpace ℝ (Fin 2), ∫⁻ p : ℝ, ENNReal.ofReal (|C| * |E v|) *
        (ENNReal.ofReal |‖v‖ ^ 2 / 2 * (-(p ^ 2)⁻¹)| * ENNReal.ofReal |D (‖v‖ ^ 2 / 2 * p⁻¹ + c)|)
        ≤ ENNReal.ofReal (|C| * |E v|) * (2 * ∫⁻ m, ENNReal.ofReal |D m|) := by
      intro v
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rcases (sq_nonneg ‖v‖).lt_or_eq with hv | hv
      · exact lintegral_abs_deriv_inv_le (‖v‖ ^ 2 / 2) c (by linarith)
          (fun m => ENNReal.ofReal |D m|)
      · simp [← hv]
    refine (lintegral_mono fun v => (hin v).trans_eq' rfl).trans_lt ?_
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (hD.abs.lintegral_lt_top).ne)]
    exact ENNReal.mul_lt_top ((hE.abs.const_mul |C|).lintegral_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hD.abs.lintegral_lt_top)
  refine hHi.mono' ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ)).mul hGc).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, hHdef]
  refine mul_le_mul_of_nonneg_left ((hG _ _).trans ?_) (abs_nonneg _)
  calc C * D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) * E p.2
      ≤ |C * D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) * E p.2| := le_abs_self _
    _ = |C| * |E p.2| * |D (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c)| := by rw [abs_mul, abs_mul]; ring

/-- **[R.15a.3.p2j.h246] The [H3] decay weight at `N = 2` of the handbag `![k̂, k̂]`,
`k̂ = ⟨A, m, v⟩`, dominates a product**: with `A > 0`, `M ≠ 0`,
`((1 + (|2Am − ‖v‖²| + ‖v‖²)/M²)^{−2})² ≤ (1 + (2A/M² · m)²)⁻¹ (1 + ‖M⁻¹ v‖²)^{−2}`. -/
theorem decay_two_le_prod {A M : ℝ} (hA : 0 < A) (hM : M ≠ 0) (m : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^ (-(2 : ℝ))) ^ 2 ≤
      (1 + (2 * A / M ^ 2 * m) ^ 2)⁻¹ * (1 + ‖M⁻¹ • v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
  have hM2 : 0 < M ^ 2 := lt_of_le_of_ne (sq_nonneg M) (Ne.symm (pow_ne_zero 2 hM))
  set w := ‖v‖ ^ 2 with hw
  have hw0 : 0 ≤ w := sq_nonneg _
  set Y := 1 + (|2 * A * m - w| + w) / M ^ 2 with hY
  set u := 2 * A / M ^ 2 * m with hu
  set t := w / M ^ 2 with ht
  have hnv : ‖M⁻¹ • v‖ ^ 2 = t := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht, inv_pow, div_eq_inv_mul]
  have h1 : 1 + |u| ≤ Y := by
    have : |2 * A * m| ≤ |2 * A * m - w| + w := by
      calc |2 * A * m| = |(2 * A * m - w) + w| := by ring_nf
        _ ≤ |2 * A * m - w| + |w| := abs_add_le _ _
        _ = |2 * A * m - w| + w := by rw [abs_of_nonneg hw0]
    have hu' : |u| = |2 * A * m| / M ^ 2 := by
      simp only [hu, abs_mul, abs_div, abs_of_pos hM2, abs_of_pos hA, abs_two]; ring
    rw [hY, hu']
    gcongr
  have h2 : 1 + t ≤ Y := by
    rw [hY, ht]
    gcongr
    linarith [abs_nonneg (2 * A * m - w)]
  have hY1 : 1 ≤ Y := le_trans (by linarith [abs_nonneg u]) h1
  have hY0 : 0 < Y := by linarith
  rw [hnv, show (-(4 : ℝ) / 2) = -2 by norm_num, Real.rpow_neg hY0.le,
    Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_two, inv_pow, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have hu2 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
  calc (1 + u ^ 2) * (1 + t) ^ 2 ≤ (1 + |u|) ^ 2 * (1 + t) ^ 2 := by gcongr
    _ ≤ Y ^ 2 * Y ^ 2 := by
        gcongr
    _ = (Y ^ 2) ^ 2 := by ring

/-- **[R.15a.3.p2j.h247] Integrability of the projected handbag slice family from the decay
bound**: if `G` is measurable and bounded by `C` times the [H3] weight at `N = 2` of
`![⟨A, m, v⟩, ⟨A, m, v⟩]` (`A > 0`, `M ≠ 0`), then `(p, v) ↦ |∂m/∂p| G(m, v)`,
`m = (‖v‖²/2) p⁻¹ + c`, is integrable ([R.15a.3.p2j.h245], [R.15a.3.p2j.h246]). -/
theorem integrable_slope_slice_of_decay {G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hGm : Measurable (Function.uncurry G)) {A M C : ℝ} (hA : 0 < A) (hM : M ≠ 0) (hC : 0 ≤ C)
    (hG : ∀ m v, ‖G m v‖ ≤
      C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^ (-(2 : ℝ))) ^ 2) (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) * G (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2) := by
  have hM2 : 0 < M ^ 2 := lt_of_le_of_ne (sq_nonneg M) (Ne.symm (pow_ne_zero 2 hM))
  refine integrable_slope_slice hGm (D := fun m => (1 + (2 * A / M ^ 2 * m) ^ 2)⁻¹)
    (E := fun v => (1 + ‖M⁻¹ • v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (by fun_prop) (by fun_prop)
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity))
    ((integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)).comp_smul (inv_ne_zero hM))
    (C := C) (fun m v => ?_) c
  rw [mul_assoc]
  exact (hG m v).trans (mul_le_mul_of_nonneg_left (decay_two_le_prod hA hM m v) hC)

/-- **[R.15a.3.p2j.h248] Continuity of the projected handbag amplitude** from [H3] `holder`:
for `0 < A < P⁺` the configuration `![⟨A, m, v⟩, ⟨A, m, v⟩]` is interior at a fixed margin, so
`(m, v) ↦ amp(⟨A, m, v⟩, ⟨A, m, v⟩)` is continuous ([R.15a.3.p2j.h107]). -/
theorem continuous_handbagAmp_proj {nf : ℕ} (k : Kin nf) (hT : k.T.CollinearScaling)
    (f : Fin nf) {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (x : Fin 3 × Fin 4 × Fin 4) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      handbagAmp k f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x) := by
  have hP := k.T.Pplus_pos
  have ht0 : 0 < A / k.T.Pplus := div_pos hA hP
  have ht1 : A / k.T.Pplus < 1 := (div_lt_one hP).2 hAP
  set t0 := A / k.T.Pplus with ht0def
  set δ := min t0 (1 - t0) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min ht0 (by linarith))
  have hδ1 : δ ≤ t0 := by have := min_le_left t0 (1 - t0); rw [hδdef]; linarith
  have hδ2 : t0 ≤ 1 - δ := by have := min_le_right t0 (1 - t0); rw [hδdef]; linarith
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  simp only [handbagAmp]
  refine continuousAt_amp_of_holder hT [(.quark f, true), (.antiquark f, false)] _ _
    (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]) z0 ?_ hδ
    (Eventually.of_forall fun z => interiorConserving_handbag k.T f _ hδ1 hδ2 hA)
  have hd : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      k.T.collinearDist (legs := [(.quark f, true), (.antiquark f, false)])
        ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩] ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]) := by
    simp only [TargetSubgraph.collinearDist, handbag_ks_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, List.length_cons, List.length_nil]
    fun_prop
  have h0 : k.T.collinearDist (legs := [(.quark f, true), (.antiquark f, false)])
      ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]
        ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩] = 0 := by
    simp [TargetSubgraph.collinearDist]
  have := hd.tendsto z0
  rwa [h0] at this

/-- **[R.15a.3.p2j.h249] [H3] decay at the projected handbag** `![⟨A, m, v⟩, ⟨A, m, v⟩]` at
`N = 2`: for `0 < A < P⁺` a constant `C ≥ 0` with
`‖amp‖ ≤ C ((1 + (|2Am − ‖v‖²| + ‖v‖²)/m_T²)^{−2})²` (the factor `(|A/P⁺|^{1−η})²` is a
positive constant). -/
theorem exists_handbagAmp_proj_bound {nf : ℕ} (k : Kin nf) (hT : k.T.CollinearScaling)
    (f : Fin nf) {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (x : Fin 3 × Fin 4 × Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖handbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ x‖ ≤
        C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
  obtain ⟨η, -, -, hdec⟩ := hT.decayMargin.margin
  obtain ⟨C, -, hC⟩ := hdec [(.quark f, true), (.antiquark f, false)]
    (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim))
    _ (k.T.margin_pos hAP) 2
  have hP := k.T.Pplus_pos
  have hc0p : 0 < (|A / k.T.Pplus| ^ (1 - η)) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos (abs_pos.2 (div_pos hA hP).ne') _) 2
  refine ⟨max C 0 / (|A / k.T.Pplus| ^ (1 - η)) ^ 2, by positivity, fun m v => ?_⟩
  have h := hC ![⟨A, m, v⟩, ⟨A, m, v⟩] (k.T.two_leg_margin _ _ _ le_rfl)
  simp only [TargetSubgraph.decayWeight, handbag_ks_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, List.length_cons, List.length_nil] at h
  have hdot : LC.dot ⟨A, m, v⟩ ⟨A, m, v⟩ = 2 * A * m - ‖v‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  rw [hdot] at h
  have hW : 0 ≤ ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 :=
    sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0p, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)

end CtGraphs

end DISFact
