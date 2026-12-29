import DISFact.Assembly.UVCtCurrentSlope

/-!
# [H.B1.h2]–[H.B1.h17] The `Q → ∞` limit of a one-cut handbag integral

Step 1 of the plan for [H.B1] (B130). The bare handbag is an integral over the light-front part `(p⁺, p_T)` of the cut
quark ([R.15a.3.p2j.h110]). In the variables `(k⁻, k_T)` of the target leg, with `u = k⁻ + q⁻ > 0` the minus component of
the cut quark, `p⁺ = k_T²/(2u)` and `k⁺ = x_N P⁺ + p⁺`. For `u ≥ 1` the integrand is dominated by `BornAmp.bound`; for
`u < 1` one has `|k⁻| ≥ q⁻ − 1`, so it gives `O((q⁻)⁻²)` times the integral of `1/u` over `k_T² ≤ 2P⁺u`, `u < 1`.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ} {ι : Type*} [Fintype ι]

/-- **[H.B1.h2]** Transverse plane. -/
abbrev TPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- **[H.B1.h3]** Cut integrand of a handbag with target amplitude `a x (k⁺, k⁻, k_T)`, Born functional `φ`,
`A = −q⁺`, `s = q⁻`, as a function of the light-front part `p` of the cut momentum. -/
noncomputable def bornCutFun (a : ι → ℝ × ℝ × TPlane → ℂ) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) (A s : ℝ)
    (p : ℝ × TPlane) : ℂ :=
  (LF.cutFactor p.1 : ℂ) * ∑ x, a x (p.1 + A, LF.onShellMinus p.1 p.2 - s, p.2) * φ x (cvec (LF.onShell p))

/-- **[H.B1.h4]** The integrand [H.B1.h3] in the variables `z = (k⁻, k_T)`, including the Jacobian. -/
noncomputable def bornPull (a : ι → ℝ × ℝ × TPlane → ℂ) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) (A s : ℝ)
    (z : ℝ × TPlane) : ℂ :=
  if 0 < z.1 + s then ((Real.pi / (z.1 + s) : ℝ) : ℂ) * ∑ x, a x (‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A, z.1, z.2) *
    φ x (cvec ⟨‖z.2‖ ^ 2 / (2 * (z.1 + s)), z.1 + s, z.2⟩) else 0

/-- **[H.B1.h5]** What is used of the target amplitude: support, continuity for `0 < k⁺ < P`, and decay in `k⁻` and
`k_T` uniformly for `k⁺` bounded below, up to `k⁺ = P` (total power `5/4 + 7/4 = 3`). -/
structure BornAmp (P : ℝ) (a : ι → ℝ × ℝ × TPlane → ℂ) : Prop where
  /-- support -/
  supp : ∀ x y, a x y ≠ 0 → |y.1| ≤ P
  /-- continuity in the interior -/
  cont : ∀ x y, 0 < y.1 → y.1 < P → ContinuousAt (a x) y
  /-- decay away from `k⁺ = 0` -/
  bound : ∀ A₀ : ℝ, 0 < A₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, A₀ ≤ y.1 →
    ‖a x y‖ ≤ C * ((1 + |y.2.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖y.2.2‖) ^ (-(7 / 2) : ℝ))

/-- **[H.B1.h6]** Change of variables `p⁺ = k_T²/(2(k⁻ + s))` at fixed `k_T ≠ 0`. -/
theorem integral_bornCutFun_slice (a : ι → ℝ × ℝ × TPlane → ℂ) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) (A s : ℝ)
    {v : TPlane} (hv : v ≠ 0) :
    ∫ p : ℝ, bornCutFun a φ A s (p, v) = ∫ m : ℝ, bornPull a φ A s (m, v) := by
  have hc : 0 < ‖v‖ ^ 2 / 2 := by positivity
  set c := ‖v‖ ^ 2 / 2 with hcdef
  have himg : (fun u : ℝ => c / u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos hc hu
    · intro hy
      exact ⟨c / y, div_pos hc hy, by have := (Set.mem_Ioi.1 hy).ne'; field_simp⟩
  have hinj : Set.InjOn (fun u : ℝ => c / u) (Set.Ioi 0) := by
    intro u hu w hw h
    have h1 := (Set.mem_Ioi.1 hu).ne'
    have h2 := (Set.mem_Ioi.1 hw).ne'
    have h3 : c / u = c / w := h
    rw [div_eq_div_iff h1 h2] at h3
    exact (mul_left_cancel₀ hc.ne' h3).symm
  have hder : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c / u) (-c / u ^ 2) (Set.Ioi 0) u := by
    intro u hu
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv (Set.mem_Ioi.1 hu).ne').const_mul c).hasDerivWithinAt (s := Set.Ioi 0)
  have h1 : ∫ p : ℝ, bornCutFun a φ A s (p, v) = ∫ p in Set.Ioi (0 : ℝ), bornCutFun a φ A s (p, v) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      simp [bornCutFun, LF.cutFactor, show ¬ 0 < p from hp]).symm
  have h2 : ∫ m : ℝ, bornPull a φ A s (m, v) = ∫ u in Set.Ioi (0 : ℝ), bornPull a φ A s (u - s, v) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [bornPull, show ¬ 0 < u from hu]]
    exact (integral_sub_right_eq_self (fun m => bornPull a φ A s (m, v)) s).symm
  rw [h1, h2]
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := hu
  have hcu : 0 < c / u := div_pos hc hu0
  have e1 : ‖v‖ ^ 2 / (2 * (c / u)) = u := by
    rw [hcdef]
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    field_simp
  have e2 : ‖v‖ ^ 2 / (2 * u) = c / u := by rw [hcdef]; ring
  have e3 : |-c / u ^ 2| = c / u ^ 2 := by rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  simp only [bornCutFun, bornPull, LF.cutFactor, LF.onShell, LF.onShellMinus, sub_add_cancel, hu0, hcu, ↓reduceIte,
    e1, e2, e3]
  have e4 : c / u ^ 2 * (Real.pi / (c / u)) = Real.pi / u := by field_simp
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, e4]

/-- **[H.B1.h7]** Integrated form of [H.B1.h6]. -/
theorem integral_bornCutFun_eq (a : ι → ℝ × ℝ × TPlane → ℂ) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) (A s : ℝ)
    (h1 : Integrable (bornCutFun a φ A s)) (h2 : Integrable (bornPull a φ A s)) :
    ∫ p, bornCutFun a φ A s p = ∫ z, bornPull a φ A s z := by
  rw [Measure.volume_eq_prod] at h1 h2 ⊢
  rw [integral_prod_symm _ h1, integral_prod_symm _ h2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : TPlane)] with v hv
  exact integral_bornCutFun_slice a φ A s hv

/-- **[H.B1.h8]** The photon-vector components are jointly continuous in the light-cone components. -/
theorem continuous_cvec_comps : Continuous fun y : ℝ × ℝ × TPlane => cvec ⟨y.1, y.2.1, y.2.2⟩ := by
  have hc : ∀ i, Continuous fun y : ℝ × ℝ × TPlane => y.2.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_snd)
  refine continuous_pi fun μ => ?_
  show Continuous fun y : ℝ × ℝ × TPlane => DiracModel4.η μ * ((LC.toMink ⟨y.1, y.2.1, y.2.2⟩ μ : ℝ) : ℂ)
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  fin_cases μ
  · exact (continuous_fst.add (continuous_fst.comp continuous_snd)).div_const _
  · exact hc 0
  · exact hc 1
  · exact (continuous_fst.sub (continuous_fst.comp continuous_snd)).div_const _

/-- **[H.B1.h9]** Homogeneity of the photon vector. -/
theorem cvec_real_smul (c p m : ℝ) (v : TPlane) :
    (c : ℂ) • cvec ⟨p, m, v⟩ = cvec ⟨c * p, c * m, c • v⟩ := by
  funext μ
  fin_cases μ <;> simp [cvec, LC.toMink] <;> ring

section Bounds

variable {P : ℝ} {a : ι → ℝ × ℝ × TPlane → ℂ}

/-- **[H.B1.h10]** Common bound: for `A ≥ A₀`, `u = k⁻ + s > 0`, the integrand is `0` unless `k_T² ≤ 2Pu`, and is bounded by
the decay weights times `1 + (P + ‖k_T‖)/u`. -/
theorem exists_bornPull_bound (ha : BornAmp P a) (hP0 : 0 < P) {A₀ : ℝ} (hA₀ : 0 < A₀) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ), (∀ x, ‖φ x‖ ≤ B) → ∀ A s z, A₀ ≤ A → 0 < z.1 + s →
      (bornPull a φ A s z ≠ 0 → ‖z.2‖ ^ 2 ≤ 2 * P * (z.1 + s)) ∧
      ‖bornPull a φ A s z‖ ≤ K * ((1 + |z.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ)) * (1 + (P + ‖z.2‖) / (z.1 + s)) := by
  obtain ⟨C, hC0, hC⟩ := ha.bound A₀ hA₀
  refine ⟨Real.pi * (Fintype.card ι * (C * B)), by positivity, fun φ hφ A s z hA hu => ?_⟩
  set u := z.1 + s with hudef
  set p := ‖z.2‖ ^ 2 / (2 * u) with hpdef
  set W := (1 + |z.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hsupp : ∀ x, a x (p + A, z.1, z.2) ≠ 0 → p ≤ P := fun x hx => by
    have h := ha.supp x _ hx
    have h' : p + A ≤ P := (le_abs_self _).trans h
    linarith
  have hval : bornPull a φ A s z = ((Real.pi / u : ℝ) : ℂ) * ∑ x, a x (p + A, z.1, z.2) * φ x (cvec ⟨p, u, z.2⟩) := by
    rw [bornPull, ite_eq_left hu]
  constructor
  · intro hne
    rw [hval] at hne
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    have h := hsupp x (left_ne_zero_of_mul hx)
    rw [hpdef, div_le_iff₀ (by positivity)] at h
    linarith
  · by_cases hP : p ≤ P
    · have hterm : ∀ x, ‖a x (p + A, z.1, z.2) * φ x (cvec ⟨p, u, z.2⟩)‖ ≤ C * B * W * (u + (P + ‖z.2‖)) := by
        intro x
        have h1 := hC x (p + A, z.1, z.2) (by change A₀ ≤ p + A; linarith)
        have h2 : ‖φ x (cvec ⟨p, u, z.2⟩)‖ ≤ B * (u + (P + ‖z.2‖)) := by
          refine ((φ x).le_opNorm _).trans (mul_le_mul (hφ x) ?_ (norm_nonneg _) hB)
          refine (norm_cvec_le _).trans ?_
          change |p| + |u| + ‖z.2‖ ≤ _
          rw [abs_of_nonneg hp0, abs_of_pos hu]
          linarith
        rw [norm_mul]
        exact (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 hW0)).trans (le_of_eq (by ring))
      rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc Real.pi / u * ‖∑ x, a x (p + A, z.1, z.2) * φ x (cvec ⟨p, u, z.2⟩)‖
          ≤ Real.pi / u * (Fintype.card ι * (C * B * W * (u + (P + ‖z.2‖)))) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le_of_le _ fun x _ => hterm x).trans ?_) (by positivity)
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = _ := by field_simp
    · have hz : bornPull a φ A s z = 0 := by
        rw [hval]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left ?_ _)
        by_contra h
        exact hP (hsupp x h)
      rw [hz, norm_zero]
      positivity

/-- **[H.B1.h11]** Dominating function for `u ≥ 1`. -/
noncomputable def bornDom (z : ℝ × TPlane) : ℝ := (1 + ‖z.1‖) ^ (-(5 / 4) : ℝ) * (1 + ‖z.2‖) ^ (-(5 / 2) : ℝ)

/-- **[H.B1.h11a]** [H.B1.h11] is integrable. -/
theorem integrable_bornDom : Integrable bornDom := by
  rw [Measure.volume_eq_prod]
  refine Integrable.mul_prod (integrable_one_add_norm ?_) (integrable_one_add_norm ?_)
  · rw [Module.finrank_self]; norm_num
  · rw [finrank_euclideanSpace_fin]; norm_num

/-- **[H.B1.h12]** Dominating function for `u < 1`: `1/u` on `k_T² ≤ 2Pu`. -/
noncomputable def bornEdge (P : ℝ) (z : ℝ × TPlane) : ℝ :=
  {z : ℝ × TPlane | (0 < z.1 ∧ z.1 < 1) ∧ ‖z.2‖ ^ 2 ≤ 2 * P * z.1}.indicator (fun z => z.1⁻¹) z

/-- **[H.B1.h12b]** [H.B1.h12] is non-negative. -/
theorem bornEdge_nonneg (P : ℝ) (z : ℝ × TPlane) : 0 ≤ bornEdge P z := by
  unfold bornEdge
  refine Set.indicator_nonneg (fun y hy => ?_) _
  have hy' : (0 < y.1 ∧ y.1 < 1) ∧ ‖y.2‖ ^ 2 ≤ 2 * P * y.1 := hy
  exact (inv_pos.2 hy'.1.1).le

/-- **[H.B1.h12a]** [H.B1.h12] is integrable: the disc has area `2πPu`. -/
theorem integrable_bornEdge (hP : 0 < P) : Integrable (bornEdge P) := by
  have hS : MeasurableSet {z : ℝ × TPlane | (0 < z.1 ∧ z.1 < 1) ∧ ‖z.2‖ ^ 2 ≤ 2 * P * z.1} := by
    have s1 : MeasurableSet {z : ℝ × TPlane | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
    have s2 : MeasurableSet {z : ℝ × TPlane | z.1 < 1} := measurableSet_lt measurable_fst measurable_const
    have s3 : MeasurableSet {z : ℝ × TPlane | ‖z.2‖ ^ 2 ≤ 2 * P * z.1} := measurableSet_le (by fun_prop) (by fun_prop)
    exact (s1.inter s2).inter s3
  have hm : AEStronglyMeasurable (bornEdge P) ((volume : Measure ℝ).prod (volume : Measure TPlane)) :=
    ((measurable_fst.inv).indicator hS).aestronglyMeasurable
  have hsl : ∀ u : ℝ, 0 < u → u < 1 → (fun v : TPlane => bornEdge P (u, v)) =
      (Metric.closedBall (0 : TPlane) (Real.sqrt (2 * P * u))).indicator (fun _ => u⁻¹) := by
    intro u h0 h1
    funext v
    have : ‖v‖ ^ 2 ≤ 2 * P * u ↔ ‖v‖ ≤ Real.sqrt (2 * P * u) := (Real.le_sqrt (norm_nonneg _) (by positivity)).symm
    simp [bornEdge, Set.indicator, h0, h1, this]
  have hsl0 : ∀ u : ℝ, ¬ (0 < u ∧ u < 1) → (fun v : TPlane => bornEdge P (u, v)) = fun _ => 0 := by
    intro u h
    funext v
    simp only [bornEdge]
    exact Set.indicator_of_notMem (fun h' : (0 < u ∧ u < 1) ∧ ‖v‖ ^ 2 ≤ 2 * P * u => h h'.1) _
  rw [Measure.volume_eq_prod, integrable_prod_iff hm]
  constructor
  · refine ae_of_all _ fun u => ?_
    by_cases h : 0 < u ∧ u < 1
    · rw [hsl u h.1 h.2, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
    · rw [hsl0 u h]
      exact integrable_zero _ _ _
  · have e : (fun u : ℝ => ∫ v : TPlane, ‖bornEdge P (u, v)‖) = (Set.Ioo (0 : ℝ) 1).indicator
        (fun _ => 2 * P * (volume : Measure TPlane).real (Metric.closedBall 0 1)) := by
      funext u
      by_cases h : 0 < u ∧ u < 1
      · have h1 : (fun v : TPlane => ‖bornEdge P (u, v)‖) =
            (Metric.closedBall (0 : TPlane) (Real.sqrt (2 * P * u))).indicator (fun _ => u⁻¹) := by
          funext v
          rw [show bornEdge P (u, v) = _ from congrFun (hsl u h.1 h.2) v]
          have := h.1
          exact Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        have h0 := h.1.ne'
        rw [h1, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          Measure.addHaar_real_closedBall' _ _ (Real.sqrt_nonneg _), finrank_euclideanSpace_fin,
          Real.sq_sqrt (mul_nonneg (by positivity) h.1.le), Set.indicator_of_mem (show u ∈ Set.Ioo (0 : ℝ) 1 from h),
          smul_eq_mul]
        field_simp
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioo (0 : ℝ) 1 from h)]
        have : (fun v : TPlane => ‖bornEdge P (u, v)‖) = fun _ => 0 := by
          funext v
          rw [show bornEdge P (u, v) = 0 from congrFun (hsl0 u h) v, norm_zero]
        rw [this, integral_zero]
    rw [e, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)

/-- **[H.B1.h13]** The two bounds: [H.B1.h11] for `u ≥ 1`, and `s^{−5/4}` times the shifted [H.B1.h12] for `u < 1`. -/
theorem exists_bornPull_dom (ha : BornAmp P a) (hP : 0 < P) {A₀ : ℝ} (hA₀ : 0 < A₀) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ), (∀ x, ‖φ x‖ ≤ B) → ∀ A s z, A₀ ≤ A → 1 ≤ s →
      (1 ≤ z.1 + s → ‖bornPull a φ A s z‖ ≤ K * bornDom z) ∧
      (z.1 + s < 1 → ‖bornPull a φ A s z‖ ≤ K * s ^ (-(5 / 4) : ℝ) * bornEdge P (z.1 + s, z.2)) := by
  obtain ⟨K, hK0, hK⟩ := exists_bornPull_bound ha hP hA₀ B hB
  refine ⟨K * (P + 2), by positivity, fun φ hφ A s z hA hs => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · obtain ⟨-, h⟩ := hK φ hφ A s z hA (by linarith)
    refine h.trans ?_
    have hv := norm_nonneg z.2
    have h1 : 1 + (P + ‖z.2‖) / (z.1 + s) ≤ (P + 2) * (1 + ‖z.2‖) := by
      have : (P + ‖z.2‖) / (z.1 + s) ≤ P + ‖z.2‖ := div_le_self (by positivity) hu
      nlinarith
    have e : (1 + ‖z.2‖) ^ (-(5 / 2) : ℝ) = (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * (1 + ‖z.2‖) := by
      rw [← Real.rpow_add_one (by positivity)]
      norm_num
    calc _ ≤ K * ((1 + |z.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ)) * ((P + 2) * (1 + ‖z.2‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
          rw [bornDom, e, Real.norm_eq_abs]
          ring
  · by_cases hne : bornPull a φ A s z = 0
    · rw [hne, norm_zero]
      exact mul_nonneg (by positivity) (bornEdge_nonneg P _)
    have hu0 : 0 < z.1 + s := by
      by_contra h
      exact hne (by rw [bornPull, ite_eq_right h])
    obtain ⟨h1, h⟩ := hK φ hφ A s z hA hu0
    have hmem : (z.1 + s, z.2) ∈ {z : ℝ × TPlane | (0 < z.1 ∧ z.1 < 1) ∧ ‖z.2‖ ^ 2 ≤ 2 * P * z.1} :=
      ⟨⟨hu0, hu⟩, h1 hne⟩
    rw [bornEdge, Set.indicator_of_mem hmem]
    refine h.trans ?_
    have hv := norm_nonneg z.2
    have hs0 : 0 < s := by linarith
    have h2 : (1 + |z.1|) ^ (-(5 / 4) : ℝ) ≤ s ^ (-(5 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hs0 (by linarith [neg_le_abs z.1]) (by norm_num)
    have h3 : (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * (1 + (P + ‖z.2‖) / (z.1 + s)) ≤ (P + 2) * (z.1 + s)⁻¹ := by
      have h4 : 1 + (P + ‖z.2‖) / (z.1 + s) ≤ (P + 2) * (1 + ‖z.2‖) * (z.1 + s)⁻¹ := by
        have h5 : 1 ≤ (z.1 + s)⁻¹ := (one_le_inv₀ hu0).2 hu.le
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg hP.le hv]
      have h6 : (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * (1 + ‖z.2‖) ≤ 1 := by
        rw [← Real.rpow_add_one (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc _ ≤ (1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * ((P + 2) * (1 + ‖z.2‖) * (z.1 + s)⁻¹) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ((1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * (1 + ‖z.2‖)) * ((P + 2) * (z.1 + s)⁻¹) := by ring
        _ ≤ 1 * ((P + 2) * (z.1 + s)⁻¹) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := one_mul _
    calc _ = K * (1 + |z.1|) ^ (-(5 / 4) : ℝ) * ((1 + ‖z.2‖) ^ (-(7 / 2) : ℝ) * (1 + (P + ‖z.2‖) / (z.1 + s))) := by ring
      _ ≤ K * s ^ (-(5 / 4) : ℝ) * ((P + 2) * (z.1 + s)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hK0) h3 (by positivity) (by positivity)
      _ = _ := by ring

/-- **[H.B1.h14]** Measurability of [H.B1.h4]: continuous on `0 < u`, `k_T² < 2(P − A)u`, zero outside up to a null set. -/
theorem aestronglyMeasurable_bornPull (ha : BornAmp P a) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) {A : ℝ} (hA : 0 < A)
    (hAP : A < P) (s : ℝ) : AEStronglyMeasurable (bornPull a φ A s) := by
  set U : Set (ℝ × TPlane) := {z | 0 < z.1 + s ∧ ‖z.2‖ ^ 2 < 2 * (P - A) * (z.1 + s)} with hU
  have o1 : IsOpen {z : ℝ × TPlane | 0 < z.1 + s} := isOpen_lt continuous_const (by fun_prop)
  have o2 : IsOpen {z : ℝ × TPlane | ‖z.2‖ ^ 2 < 2 * (P - A) * (z.1 + s)} := isOpen_lt (by fun_prop) (by fun_prop)
  have hUo : IsOpen U := o1.inter o2
  have hc : ContinuousOn (bornPull a φ A s) U := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have hz0 : z.1 + s ≠ 0 := hz.1.ne'
    have hz2 : 2 * (z.1 + s) ≠ 0 := mul_ne_zero two_ne_zero hz0
    have hp : ContinuousAt (fun z : ℝ × TPlane => ‖z.2‖ ^ 2 / (2 * (z.1 + s))) z := by
      fun_prop (disch := assumption)
    have hev : (fun z : ℝ × TPlane => ((Real.pi / (z.1 + s) : ℝ) : ℂ) *
        ∑ x, a x (‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A, z.1, z.2) *
          φ x (cvec ⟨‖z.2‖ ^ 2 / (2 * (z.1 + s)), z.1 + s, z.2⟩)) =ᶠ[𝓝 z] bornPull a φ A s := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      rw [bornPull, ite_eq_left hw.1]
    refine ContinuousAt.congr ?_ hev
    refine ContinuousAt.mul ?_ (tendsto_finsetSum _ fun x _ => ContinuousAt.mul ?_ ?_)
    · exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_fst.add continuousAt_const) hz0)
    · have h1 : 0 < ‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A := by have := hz.1; positivity
      have h2 : ‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A < P := by
        have h3 : ‖z.2‖ ^ 2 / (2 * (z.1 + s)) < P - A := by
          rw [div_lt_iff₀ (by linarith [hz.1])]
          linarith [hz.2]
        linarith
      exact ContinuousAt.comp (f := fun z : ℝ × TPlane => (‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A, z.1, z.2))
        (ha.cont x (‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A, z.1, z.2) h1 h2)
        ((hp.add continuousAt_const).prodMk continuousAt_id)
    · exact (φ x).continuous.continuousAt.comp (continuous_cvec_comps.continuousAt.comp
        (f := fun z : ℝ × TPlane => (‖z.2‖ ^ 2 / (2 * (z.1 + s)), z.1 + s, z.2))
        (hp.prodMk ((continuousAt_fst.add continuousAt_const).prodMk continuousAt_snd)))
  have hN : volume {z : ℝ × TPlane | ‖z.2‖ ^ 2 = 2 * (P - A) * (z.1 + s)} = 0 := by
    have hm : MeasurableSet {z : ℝ × TPlane | ‖z.2‖ ^ 2 = 2 * (P - A) * (z.1 + s)} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine ae_of_all _ fun m => ?_
    refine measure_mono_null (t := Metric.sphere (0 : TPlane) (Real.sqrt (2 * (P - A) * (m + s)))) ?_
      (Measure.addHaar_sphere _ _ _)
    intro v hv
    have hv' : ‖v‖ ^ 2 = 2 * (P - A) * (m + s) := hv
    rw [mem_sphere_zero_iff_norm, ← hv', Real.sqrt_sq (norm_nonneg _)]
  refine ((aestronglyMeasurable_indicator_iff hUo.measurableSet).2 (hc.aestronglyMeasurable hUo.measurableSet)).congr ?_
  have hN' : ∀ᵐ z : ℝ × TPlane, ‖z.2‖ ^ 2 ≠ 2 * (P - A) * (z.1 + s) := by
    rw [ae_iff]; simpa using hN
  filter_upwards [hN'] with z hz
  by_cases hzU : z ∈ U
  · exact Set.indicator_of_mem hzU _
  rw [Set.indicator_of_notMem hzU, bornPull]
  split_ifs with hu
  · refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left ?_ _)).symm
    by_contra h
    have h1 : ‖z.2‖ ^ 2 / (2 * (z.1 + s)) + A ≤ P := (le_abs_self _).trans (ha.supp x _ h)
    have h2 : ‖z.2‖ ^ 2 / (2 * (z.1 + s)) ≤ P - A := by linarith
    rw [div_le_iff₀ (by linarith)] at h2
    exact hzU ⟨hu, lt_of_le_of_ne (by linarith) hz⟩
  · rfl

/-- **[H.B1.h15]** Limit integrand: the target amplitude at `k⁺ = A`, `Φ` at the minus direction. -/
noncomputable def bornLim (a : ι → ℝ × ℝ × TPlane → ℂ) (φ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ) (A : ℝ) (z : ℝ × TPlane) : ℂ :=
  (Real.pi : ℂ) * ∑ x, a x (A, z.1, z.2) * φ x (cvec ⟨0, 1, 0⟩)

/-- **[H.B1.h16]** Pointwise limit of [H.B1.h4]. -/
theorem tendsto_bornPull (ha : BornAmp P a) {φ : ℝ → ι → (Fin 4 → ℂ) →L[ℂ] ℂ} {φ₀ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ}
    {A s : ℝ → ℝ} {A₁ : ℝ} (hA : Tendsto A atTop (𝓝 A₁)) (h0 : 0 < A₁) (h1 : A₁ < P) (hs : Tendsto s atTop atTop)
    (hφ : ∀ x, Tendsto (fun Q => φ Q x) atTop (𝓝 (φ₀ x))) (z : ℝ × TPlane) :
    Tendsto (fun Q => bornPull a (φ Q) (A Q) (s Q) z) atTop (𝓝 (bornLim a φ₀ A₁ z)) := by
  have hu : Tendsto (fun Q => z.1 + s Q) atTop atTop := tendsto_atTop_add_const_left _ _ hs
  have hi : Tendsto (fun Q => (z.1 + s Q)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
  have hp : Tendsto (fun Q => ‖z.2‖ ^ 2 / (2 * (z.1 + s Q))) atTop (𝓝 0) := by
    have := hi.const_mul (‖z.2‖ ^ 2 / 2)
    rw [mul_zero] at this
    exact this.congr fun Q => by rw [← div_eq_mul_inv, div_div]
  have hv : Tendsto (fun Q => (z.1 + s Q)⁻¹ • z.2) atTop (𝓝 0) := by
    simpa using hi.smul_const z.2
  have hw : Tendsto (fun Q => cvec ⟨(z.1 + s Q)⁻¹ * (‖z.2‖ ^ 2 / (2 * (z.1 + s Q))), 1, (z.1 + s Q)⁻¹ • z.2⟩) atTop
      (𝓝 (cvec ⟨0, 1, 0⟩)) := by
    have h2 := hi.mul hp
    rw [mul_zero] at h2
    have h3 : Tendsto (fun Q => ((z.1 + s Q)⁻¹ * (‖z.2‖ ^ 2 / (2 * (z.1 + s Q))), (1 : ℝ), (z.1 + s Q)⁻¹ • z.2)) atTop
        (𝓝 ((0 : ℝ), (1 : ℝ), (0 : TPlane))) := h2.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hv)
    have h4 := (continuous_cvec_comps.tendsto ((0 : ℝ), (1 : ℝ), (0 : TPlane))).comp h3
    exact h4
  have hamp : ∀ x, Tendsto (fun Q => a x (‖z.2‖ ^ 2 / (2 * (z.1 + s Q)) + A Q, z.1, z.2)) atTop
      (𝓝 (a x (A₁, z.1, z.2))) := by
    intro x
    have h2 := hp.add hA
    rw [zero_add] at h2
    exact (ha.cont x (A₁, z.1, z.2) h0 h1).tendsto.comp (h2.prodMk_nhds tendsto_const_nhds)
  have happ : ∀ x, Tendsto (fun Q => φ Q x (cvec ⟨(z.1 + s Q)⁻¹ * (‖z.2‖ ^ 2 / (2 * (z.1 + s Q))), 1,
      (z.1 + s Q)⁻¹ • z.2⟩)) atTop (𝓝 (φ₀ x (cvec ⟨0, 1, 0⟩))) := fun x =>
    (isBoundedBilinearMap_apply.continuous.tendsto (φ₀ x, cvec ⟨0, 1, 0⟩)).comp ((hφ x).prodMk_nhds hw)
  have hlim := (tendsto_finsetSum Finset.univ fun x _ => (hamp x).mul (happ x)).const_mul (Real.pi : ℂ)
  refine hlim.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with Q hQ
  have e : ((Real.pi / (z.1 + s Q) : ℝ) : ℂ) = (Real.pi : ℂ) * (((z.1 + s Q)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul]
  rw [bornPull, ite_eq_left hQ, e, mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, ← smul_eq_mul (((z.1 + s Q)⁻¹ : ℝ) : ℂ), ← map_smul, cvec_real_smul, inv_mul_cancel₀ hQ.ne']

/-- **[H.B1.h17] Limit of the handbag integral** from support, continuity and decay of the target amplitude. -/
theorem tendsto_integral_bornCutFun (ha : BornAmp P a) (hP : 0 < P) {φ : ℝ → ι → (Fin 4 → ℂ) →L[ℂ] ℂ}
    {φ₀ : ι → (Fin 4 → ℂ) →L[ℂ] ℂ} {A s : ℝ → ℝ} {A₁ : ℝ} (hA : Tendsto A atTop (𝓝 A₁)) (h0 : 0 < A₁)
    (h1 : A₁ < P) (hs : Tendsto s atTop atTop) (hφ : ∀ x, Tendsto (fun Q => φ Q x) atTop (𝓝 (φ₀ x)))
    (hint : ∀ᶠ Q in atTop, Integrable (bornCutFun a (φ Q) (A Q) (s Q))) :
    Integrable (bornLim a φ₀ A₁) ∧
      Tendsto (fun Q => ∫ p, bornCutFun a (φ Q) (A Q) (s Q) p) atTop (𝓝 (∫ z, bornLim a φ₀ A₁ z)) := by
  set B := ∑ x, (‖φ₀ x‖ + 1) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => by positivity
  obtain ⟨K, hK0, hK⟩ := exists_bornPull_dom ha hP (half_pos h0) B hB0
  have hφB : ∀ᶠ Q in atTop, ∀ x, ‖φ Q x‖ ≤ B := by
    refine eventually_all.2 fun x => ?_
    filter_upwards [(hφ x).norm.eventually_lt_const (lt_add_one _)] with Q hQ
    exact hQ.le.trans (Finset.single_le_sum (f := fun x => ‖φ₀ x‖ + 1) (fun y _ => by positivity) (Finset.mem_univ x))
  have hgood : ∀ᶠ Q in atTop, (∀ x, ‖φ Q x‖ ≤ B) ∧ A₁ / 2 ≤ A Q ∧ A Q < P ∧ 1 ≤ s Q := by
    filter_upwards [hφB, hA.eventually_const_lt (half_lt_self h0), hA.eventually_lt_const h1,
      hs.eventually_ge_atTop 1] with Q q1 q2 q3 q4
    exact ⟨q1, q2.le, q3, q4⟩
  have hS : ∀ t : ℝ, MeasurableSet {z : ℝ × TPlane | 1 ≤ z.1 + t} := fun t =>
    measurableSet_le measurable_const (by fun_prop)
  have hmeas : ∀ᶠ Q in atTop, AEStronglyMeasurable (bornPull a (φ Q) (A Q) (s Q)) := by
    filter_upwards [hgood] with Q hQ
    exact aestronglyMeasurable_bornPull ha _ (by linarith [hQ.2.1]) hQ.2.2.1 _
  have hEi : ∀ t : ℝ, Integrable fun z : ℝ × TPlane => bornEdge P (z.1 + t, z.2) := fun t => by
    have h2 := integrable_bornEdge hP
    rw [Measure.volume_eq_prod] at h2 ⊢
    exact (h2.comp_add_left ((t, 0) : ℝ × TPlane)).congr (ae_of_all _ fun z => by simp [Prod.add_def, add_comm t])
  have hEv : ∀ t : ℝ, ∫ z : ℝ × TPlane, bornEdge P (z.1 + t, z.2) = ∫ z, bornEdge P z := fun t => by
    rw [Measure.volume_eq_prod, ← integral_add_left_eq_self (bornEdge P) ((t, 0) : ℝ × TPlane)]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [Prod.add_def, add_comm t])
  have hDi := (integrable_bornDom.const_mul K)
  have hdom : ∀ᶠ Q in atTop, ∀ z, ‖{z : ℝ × TPlane | 1 ≤ z.1 + s Q}.indicator (bornPull a (φ Q) (A Q) (s Q)) z‖ ≤
      K * bornDom z := by
    filter_upwards [hgood] with Q hQ z
    by_cases hz : 1 ≤ z.1 + s Q
    · rw [Set.indicator_of_mem (show z ∈ {z : ℝ × TPlane | 1 ≤ z.1 + s Q} from hz)]
      exact (hK _ hQ.1 _ _ z hQ.2.1 hQ.2.2.2).1 hz
    · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ × TPlane | 1 ≤ z.1 + s Q} from hz), norm_zero]
      exact mul_nonneg hK0 (by unfold bornDom; positivity)
  have hedge : ∀ᶠ Q in atTop, ∀ z, ‖{z : ℝ × TPlane | 1 ≤ z.1 + s Q}ᶜ.indicator (bornPull a (φ Q) (A Q) (s Q)) z‖ ≤
      K * s Q ^ (-(5 / 4) : ℝ) * bornEdge P (z.1 + s Q, z.2) := by
    filter_upwards [hgood] with Q hQ z
    by_cases hz : 1 ≤ z.1 + s Q
    · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ × TPlane | 1 ≤ z.1 + s Q}ᶜ from fun h => h hz), norm_zero]
      exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (by linarith [hQ.2.2.2]) _)) (bornEdge_nonneg P _)
    · rw [Set.indicator_of_mem (show z ∈ {z : ℝ × TPlane | 1 ≤ z.1 + s Q}ᶜ from hz)]
      exact (hK _ hQ.1 _ _ z hQ.2.1 hQ.2.2.2).2 (not_le.1 hz)
  have hptw : ∀ z, Tendsto (fun Q => {z : ℝ × TPlane | 1 ≤ z.1 + s Q}.indicator (bornPull a (φ Q) (A Q) (s Q)) z) atTop
      (𝓝 (bornLim a φ₀ A₁ z)) := fun z => by
    refine (tendsto_bornPull ha hA h0 h1 hs hφ z).congr' ?_
    filter_upwards [(tendsto_atTop_add_const_left _ z.1 hs).eventually_ge_atTop 1] with Q hQ
    exact (Set.indicator_of_mem (show z ∈ {z : ℝ × TPlane | 1 ≤ z.1 + s Q} from hQ) _).symm
  have hmain := tendsto_integral_filter_of_dominated_convergence (μ := volume) (fun z => K * bornDom z)
    (hmeas.mono fun Q h => h.indicator (hS (s Q))) (hdom.mono fun Q h => ae_of_all _ h) hDi (ae_of_all _ hptw)
  have hrest : Tendsto (fun Q => ∫ z, {z : ℝ × TPlane | 1 ≤ z.1 + s Q}ᶜ.indicator (bornPull a (φ Q) (A Q) (s Q)) z)
      atTop (𝓝 0) := by
    have hl : Tendsto (fun Q => K * s Q ^ (-(5 / 4) : ℝ) * ∫ z, bornEdge P z) atTop (𝓝 0) := by
      have h2 : Tendsto (fun Q => s Q ^ (-(5 / 4) : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hs
      simpa using (h2.const_mul K).mul_const (∫ z, bornEdge P z)
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hedge] with Q hQ
    refine (norm_integral_le_of_norm_le ((hEi (s Q)).const_mul _) (ae_of_all _ hQ)).trans (le_of_eq ?_)
    rw [integral_const_mul, hEv]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (bornLim a φ₀ A₁) := by
      refine continuous_const.mul (continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const)
      refine continuous_iff_continuousAt.2 fun z => ?_
      exact ContinuousAt.comp (f := fun z : ℝ × TPlane => (A₁, z.1, z.2)) (ha.cont x (A₁, z.1, z.2) h0 h1)
        (continuousAt_const.prodMk continuousAt_id)
    refine hDi.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact le_of_tendsto (hptw z).norm (hdom.mono fun Q h => h z)
  · have h := hmain.add hrest
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hint, hmeas, hdom, hedge] with Q q1 q2 q3 q4
    have i1 : Integrable ({z : ℝ × TPlane | 1 ≤ z.1 + s Q}.indicator (bornPull a (φ Q) (A Q) (s Q))) :=
      hDi.mono' (q2.indicator (hS _)) (ae_of_all _ q3)
    have i2 : Integrable ({z : ℝ × TPlane | 1 ≤ z.1 + s Q}ᶜ.indicator (bornPull a (φ Q) (A Q) (s Q))) :=
      ((hEi (s Q)).const_mul _).mono' (q2.indicator (hS _).compl) (ae_of_all _ q4)
    have i3 : Integrable (bornPull a (φ Q) (A Q) (s Q)) := by
      have := i1.add i2
      rwa [Set.indicator_self_add_compl] at this
    rw [integral_bornCutFun_eq a _ _ _ q1 i3, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact congrFun (Set.indicator_self_add_compl _ _) z

end Bounds

end DISFact.CtGraphs
