import DISFact.Assembly.HardKernelRegionRealRadial

/-!
# [P5.V.1.S1] Transverse and `l⁺` integrals of an exact real cut at `Re ε < 0`

The exact graph of [P5.V.1] is evaluated with the split continuation `splitDR` and the endpoint integral
`endpointDR`. For the witness the integrand has bounded support in `l_T`. Here: criteria under which both are the
convergent integrals. They do not use the struck line, so the ladder and the vertex graphs can use them.
-/

namespace DISFact.DR

open Complex Filter Set Topology MeasureTheory Asymptotics

/-! ### Admissible slices -/

/-- **[P5.V.1.S1.a1]** A function of `ρ²` that is continuous, vanishes for large `ρ²` and is analytic from the right at
`0` has a radial continuation. Kinks at `ρ > 0` are allowed. -/
theorem radialAdmissible_of_sq {f h h₀ : ℝ → ℂ} {B : ℝ} (hf : ∀ ρ, 0 < ρ → f ρ = h (ρ ^ 2))
    (hc : ContinuousOn h (Ioi 0)) (hB : ∀ t, B ≤ t → h t = 0) (ha : AnalyticAt ℝ h₀ 0)
    (he : h =ᶠ[𝓝[>] 0] h₀) : Nonempty (RadialAdmissible f) := by
  obtain ⟨p, hp⟩ := ha
  have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact pow_pos (mem_Ioi.1 hρ) 2
  have hps : ∀ (N : ℕ) (ρ : ℝ), 0 < ρ →
      powerSum ((List.range N).map fun n => (p.coeff n, ((2 * n : ℕ) : ℂ))) ρ = p.partialSum N (ρ ^ 2) := by
    intro N ρ _
    unfold powerSum FormalMultilinearSeries.partialSum
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Function.comp_apply, cpow_natCast, FormalMultilinearSeries.apply_eq_pow_smul_coeff, real_smul]
    push_cast
    rw [← pow_mul, mul_comm]
  have hir : ∀ N : ℕ, (fun ρ => f ρ - powerSum ((List.range N).map fun n => (p.coeff n, ((2 * n : ℕ) : ℂ))) ρ)
      =O[𝓝[>] 0] fun ρ : ℝ => ρ ^ (N : ℝ) := by
    intro N
    have h1 := (hp.isBigO_sub_partialSum_pow N).mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 := h1.comp_tendsto hsq
    have h3 : (fun ρ => f ρ - powerSum ((List.range N).map fun n => (p.coeff n, ((2 * n : ℕ) : ℂ))) ρ)
        =O[𝓝[>] 0] fun ρ : ℝ => (ρ ^ 2) ^ N := by
      refine IsBigO.congr' (h2.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ρ => ?_))) ?_ EventuallyEq.rfl
      · simp
      · filter_upwards [hsq.eventually he, self_mem_nhdsWithin] with ρ h4 h5
        rw [hf ρ h5, h4, hps N ρ h5]
        simp
    refine h3.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ρ hρ
    rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hρ.1.le _)]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hρ.1, hρ.2]) N
  refine ⟨⟨?_, fun N => ⟨_, N, hir N⟩, fun N => le_rfl, fun N => ⟨[], N, ?_⟩, fun N => le_rfl⟩⟩
  · refine ContinuousOn.congr (f := fun ρ => h (ρ ^ 2)) ?_ fun ρ hρ => hf ρ hρ
    exact hc.comp (continuous_pow 2).continuousOn fun ρ hρ => pow_pos (mem_Ioi.1 hρ) 2
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (|B| + 1)] with ρ hρ
    have h1 : 0 < ρ := by linarith [abs_nonneg B]
    rw [hf ρ h1, hB _ (by nlinarith [le_abs_self B, abs_nonneg B])]
    simp [powerSum]

/-! ### Integrands with bounded support -/

/-- **[P5.V.1.S1.a2] The split continuation of an integrand with bounded support** is the convergent integral at
`Re s > 2`, if that integral has a meromorphic continuation `G`. -/
theorem splitDR_of_full {f : DRIntegrand 2} {R₁ : ℝ} (hR0 : 0 < R₁)
    (h0 : ∀ v : EuclideanSpace ℝ (Fin 2), R₁ ≤ ‖v‖ → ∀ ρ, 0 < ρ → f v ρ = 0) {G : ℂ → ℂ}
    (hG : MeromorphicOn G univ) (hGa : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ G z)
    (hI : ∀ z : ℂ, 2 < z.re → Integrable (transverseDR z 2 f) ∧ ∫ v, transverseDR z 2 f v = G z)
    {s : ℂ} (hs : 2 < s.re) : splitDR 2 f s = G s := by
  have hout : ∀ R, R₁ ≤ R → ∀ z : ℂ, ∀ v ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ,
      transverseDR z 2 f v = 0 := by
    intro R hR z v hv
    have hv' : R ≤ ‖v‖ := by simpa using hv
    unfold transverseDR
    rw [radialDRAny_of_eqOn_zero, mul_zero]
    exact fun ρ hρ => h0 v (hR.trans hv') ρ hρ
  have houtI : ∀ R, R₁ ≤ R → ∀ z : ℂ,
      IntegrableOn (transverseDR z 2 f) (Metric.ball 0 R)ᶜ ∧ pieceIntegral 2 f (Metric.ball 0 R)ᶜ z = 0 :=
    fun R hR z => ⟨integrableOn_zero.congr_fun (fun v hv => (hout R hR z v hv).symm)
      Metric.isOpen_ball.measurableSet.compl, setIntegral_eq_zero_of_forall_eq_zero (hout R hR z)⟩
  have hinI : ∀ R, R₁ ≤ R → ∀ z : ℂ, 2 < z.re →
      IntegrableOn (transverseDR z 2 f) (Metric.ball 0 R) ∧ G z = pieceIntegral 2 f (Metric.ball 0 R) z := by
    intro R hR z hz
    obtain ⟨h1, h2⟩ := hI z hz
    refine ⟨h1.integrableOn, ?_⟩
    have h3 := integral_add_compl (μ := volume)
      (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := R)).measurableSet h1
    have h4 := (houtI R hR z).2
    unfold pieceIntegral at h4 ⊢
    rw [← h2, ← h3, h4, add_zero]
  have hhalf : rightHalf 2 ∈ codiscreteWithin (rightHalf 2) := by simp
  obtain ⟨hst, -⟩ := splitDR_of_pieces (r := 2) (f := f) hR0 (K := G) fun R hR =>
    ⟨G, 0, ⟨2, hG, by filter_upwards [hhalf] with z hz; exact hinI R hR z hz⟩,
      ⟨0, fun z _ => MeromorphicAt.const 0 z, Eventually.of_forall fun z =>
        ⟨(houtI R hR z).1, (houtI R hR z).2.symm⟩⟩,
      Eventually.of_forall fun z => by simp⟩
  have hUV0 : pieceIntegral 2 f (Metric.ball 0 R₁)ᶜ = fun _ => 0 := funext fun z => (houtI R₁ le_rfl z).2
  have hIRa : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ (pieceIntegral 2 f (Metric.ball 0 R₁)) z := by
    intro z hz
    refine (hGa z hz).congr ?_
    filter_upwards [(isOpen_rightHalf 2).mem_nhds hz] with w hw
    exact (hinI R₁ le_rfl w hw).2
  rw [splitDR_apply_of_meromorphicOn hst (σ₁ := 2) (σ₂ := s.re + 1) hs (by linarith)
    (fun z hz => (hIRa z hz).meromorphicAt) (by rw [hUV0]; exact fun z _ => MeromorphicAt.const 0 z)
    (hIRa s hs) (by rw [hUV0]; exact analyticAt_const), (houtI R₁ le_rfl s).2, add_zero,
    ← (hinI R₁ le_rfl s hs).2]

/-- **[P5.V.1.S1.d1]** The transverse integrand of an exact real cut: `w = l_T − a`, isotropic part and a part linear in `w`. -/
noncomputable def linInt (a p : EuclideanSpace ℝ (Fin 2)) (F₁ F₂ : ℝ → ℂ) : DRIntegrand 2 := fun v ρ =>
  F₁ (‖v - a‖ ^ 2 + ρ ^ 2) + (inner ℝ (v - a) p : ℝ) * F₂ (‖v - a‖ ^ 2 + ρ ^ 2)

variable {F₁ F₂ : ℝ → ℂ} {B M : ℝ}

/-- **[P5.V.1.S1.a3]** The radial integral of a bounded function with bounded support, as a function of the parallel
momentum: integrable, and `0` for `b ≥ B`. -/
theorem integrable_shiftJ {F : ℝ → ℂ} (hF : ∀ t, B ≤ t → F t = 0) (hb : ∀ t, 0 < t → ‖F t‖ ≤ M) (hm : Measurable F)
    {σ : ℂ} (hσ : 0 < σ.re) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) => ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (‖w‖ ^ 2 + c)) := by
  obtain ⟨i1, -⟩ := integral_shift_cpow hF hb hm hσ
  set J : ℝ → ℂ := fun b => ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (σ - 1) * F (b + c) with hJ
  have hJ1 : IntegrableOn (fun c : ℝ => (c : ℂ) ^ ((1 : ℂ) - 1) * J c) (Ioi 0) := by
    simpa only [sub_self, cpow_zero, one_mul] using i1
  have hJ2 := integrableOn_sq_subst hJ1
  exact integrable_fun_norm_of one_le_two (g := fun t => J (t ^ 2))
    (by rw [show ((2 : ℕ) : ℂ) - 1 = 2 * 1 - 1 by norm_num]; exact hJ2)

/-- **[P5.V.1.S1.a4] The split continuation of [P5.V.1.S1.d1]** at `Re s > 2`: the linear part drops out, and the
isotropic part is its Lebesgue integral. -/
theorem splitDR_linInt (a p : EuclideanSpace ℝ (Fin 2)) (h1 : ∀ t, B ≤ t → F₁ t = 0) (h2 : ∀ t, B ≤ t → F₂ t = 0)
    (b1 : ∀ t, 0 < t → ‖F₁ t‖ ≤ M) (b2 : ∀ t, 0 < t → ‖F₂ t‖ ≤ M) (m1 : Measurable F₁) (m2 : Measurable F₂)
    (hadm : ∀ v, Nonempty (RadialAdmissible (linInt a p F₁ F₂ v))) {s : ℂ} (hs : 2 < s.re) :
    splitDR 2 (linInt a p F₁ F₂) s = isoValue F₁ s := by
  have hre : ∀ {z : ℂ}, 2 < z.re → 0 < (z / 2 - 1).re := fun {z} hz => by
    rw [sub_re, one_re, show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, re_ofReal_mul]; linarith
  -- the transverse continuation at `Re z > 2`
  have hT : ∀ z : ℂ, 2 < z.re → transverseDR z 2 (linInt a p F₁ F₂) = fun v =>
      sphereArea (z - 2) * (1 / 2) * (∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₁ (‖v - a‖ ^ 2 + c)) +
      (inner ℝ (v - a) p : ℝ) * (sphereArea (z - 2) * (1 / 2) *
        ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₂ (‖v - a‖ ^ 2 + c)) := by
    intro z hz
    funext v
    obtain ⟨A⟩ := hadm v
    have e : z - (2 : ℕ) = 2 * (z / 2 - 1) := by push_cast; ring
    have I1 := integrableOn_cpow_mul_of_support h1 b1 m1 (hre hz) (sq_nonneg ‖v - a‖)
    have I2 := integrableOn_cpow_mul_of_support h2 b2 m2 (hre hz) (sq_nonneg ‖v - a‖)
    set F : ℝ → ℂ := fun c => F₁ (‖v - a‖ ^ 2 + c) + (inner ℝ (v - a) p : ℝ) * F₂ (‖v - a‖ ^ 2 + c) with hFd
    have I : IntegrableOn (fun c : ℝ => (c : ℂ) ^ (z / 2 - 1 - 1) * F c) (Ioi 0) := by
      refine (I1.add (I2.const_mul ((inner ℝ (v - a) p : ℝ) : ℂ))).congr_fun (fun c _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, hFd]; ring
    have hI := integrableOn_sq_subst I
    have hv : linInt a p F₁ F₂ v = fun ρ : ℝ => F (ρ ^ 2) := rfl
    unfold transverseDR
    rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos (by rw [e, hv]; exact hI), radialIntegral, e, hv]
    have h3 := integral_sq_subst F (z / 2 - 1)
    have h4 : ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F c =
        (∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₁ (‖v - a‖ ^ 2 + c)) +
          (inner ℝ (v - a) p : ℝ) * ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₂ (‖v - a‖ ^ 2 + c) := by
      rw [← integral_const_mul, ← integral_add I1 (I2.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun c _ => ?_
      simp only [hFd]; ring
    rw [h4] at h3
    rw [show z - 2 = 2 * (z / 2 - 1) by ring]
    linear_combination sphereArea (2 * (z / 2 - 1)) * (1 / 2) * h3
  have hI : ∀ z : ℂ, 2 < z.re → Integrable (transverseDR z 2 (linInt a p F₁ F₂)) ∧
      ∫ v, transverseDR z 2 (linInt a p F₁ F₂) v = isoValue F₁ z := by
    intro z hz
    set J₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun w =>
      sphereArea (z - 2) * (1 / 2) * ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₁ (‖w‖ ^ 2 + c) with hJ₁
    set J₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun w =>
      sphereArea (z - 2) * (1 / 2) * ∫ c in Ioi (0 : ℝ), (c : ℂ) ^ (z / 2 - 1 - 1) * F₂ (‖w‖ ^ 2 + c) with hJ₂
    have i1 : Integrable J₁ := (integrable_shiftJ h1 b1 m1 (hre hz)).const_mul _
    have i2 : Integrable J₂ := (integrable_shiftJ h2 b2 m2 (hre hz)).const_mul _
    set g : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => (inner ℝ w p : ℝ) * J₂ w with hg
    have i3 : Integrable g := by
      refine (i2.norm.const_mul ((|B| + 1) * ‖p‖)).mono' ?_ (Eventually.of_forall fun w => ?_)
      · exact ((continuous_ofReal.comp (continuous_id.inner continuous_const)).aestronglyMeasurable).mul
          i2.aestronglyMeasurable
      · rw [hg]
        dsimp only
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        by_cases hw : ‖w‖ ≤ |B| + 1
        · exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm w p).trans
            (mul_le_mul_of_nonneg_right hw (norm_nonneg p))) (norm_nonneg _)
        · have : J₂ w = 0 := by
            rw [hJ₂]
            dsimp only
            rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
            intro c hc
            rw [h2 _ (by nlinarith [le_abs_self B, abs_nonneg B, mem_Ioi.1 hc]), mul_zero]
          rw [this]; simp
    have h3 : ∫ w, g w = 0 := by
      have h4 := integral_neg_eq_self g volume
      have h5 : ∀ w, g (-w) = -g w := fun w => by
        simp only [hg, hJ₂, inner_neg_left, norm_neg, ofReal_neg, neg_mul]
      simp only [h5, integral_neg] at h4
      have h6 : (2 : ℂ) * ∫ w, g w = 0 := by linear_combination -h4
      exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
    have h4 : ∫ w, J₁ w = isoValue F₁ z := by
      rw [← lebesgueDR_iso h1 b1 m1 hz]
      unfold lebesgueDR
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have e : z - (2 : ℕ) = 2 * (z / 2 - 1) := by push_cast; ring
      simp only [hJ₁, radialIntegral, isoInt]
      rw [← integral_sq_subst (fun c => F₁ (‖w‖ ^ 2 + c)), e, show z - 2 = 2 * (z / 2 - 1) by ring]
      ring
    rw [hT z hz]
    refine ⟨(i1.comp_sub_right a).add (i3.comp_sub_right a), ?_⟩
    refine (integral_add (i1.comp_sub_right a) (i3.comp_sub_right a)).trans ?_
    rw [integral_sub_right_eq_self J₁ a, integral_sub_right_eq_self g a, h3, h4, add_zero]
  set G : ℂ → ℂ := fun z => sphereArea z * radialDRAny (linInt a p F₁ F₂ a) z with hGd
  have hGv : ∀ z : ℂ, 0 < z.re → G z = isoValue F₁ z := by
    intro z hz
    obtain ⟨A⟩ := hadm a
    have hz2 : 0 < (z / 2).re := by
      rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, re_ofReal_mul]; linarith
    have hv : linInt a p F₁ F₂ a = fun ρ : ℝ => F₁ (0 + ρ ^ 2) := by
      funext ρ; simp [linInt]
    have hI := integrableOn_sq_subst (integrableOn_cpow_mul_of_support h1 b1 m1 hz2 le_rfl)
    have hq := integral_sq_subst (fun c => F₁ (0 + c)) (z / 2)
    rw [show 2 * (z / 2) - 1 = z - 1 by ring] at hI hq
    simp only [hGd]
    rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos (by rw [hv]; exact hI), radialIntegral, isoValue, hv]
    simp only [zero_add] at hq ⊢
    rw [← hq, sphereArea]; ring
  have hGa : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ G z := fun z hz => by
    refine (analyticAt_isoValue h1 b1 m1 (by linarith : 0 < z.re)).congr ?_
    filter_upwards [(isOpen_rightHalf 0).mem_nhds (show (0 : ℝ) < z.re by linarith)] with w hw
    exact (hGv w hw).symm
  rw [splitDR_of_full (R₁ := ‖a‖ + |B| + 1) (by positivity) ?_ (meromorphicOn_sphereArea_mul_radialDRAny _) hGa
    (fun z hz => ⟨(hI z hz).1, (hI z hz).2.trans (hGv z (by linarith)).symm⟩) hs, ← hGv s (by linarith)]
  intro v hv ρ _
  have h3 : |B| + 1 ≤ ‖v - a‖ := by linarith [norm_sub_norm_le v a]
  have h4 : B ≤ ‖v - a‖ ^ 2 + ρ ^ 2 := by nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg ρ]
  simp only [linInt, h1 _ h4, h2 _ h4, mul_zero, add_zero]

/-! ### The endpoint integral -/

/-- **[P5.V.1.S1.a5]** The regulated endpoint integral of a bounded continuous function is its integral. -/
theorem endpointRegAny_of_bounded {g : ℝ → ℂ} {L C : ℝ} (hL : 0 < L) (hc : ContinuousOn g (Ioo 0 L))
    (hb : ∀ x ∈ Ioo 0 L, ‖g x‖ ≤ C) : endpointRegAny g L = ∫ x in (0 : ℝ)..L, g x := by
  have hO : ∀ {k : ℝ → ℂ}, (∀ x ∈ Ioo 0 L, ‖k x‖ ≤ C) →
      (fun x => k x - powerSum [] x) =O[𝓝[>] 0] fun x : ℝ => x ^ (0 : ℝ) := fun {k} hk => by
    refine IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with x hx
    simpa [powerSum] using hk x hx
  have hint : IntervalIntegrable g volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine Integrable.mono' (integrableOn_const (C := C) (by simp)) (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hb x hx
  let D : EndpointData g L :=
    { L_pos := hL, cont := hc, lo := ⟨[], 0, hO hb⟩, lo_order := by norm_num
      hi := ⟨[], 0, hO fun x hx => hb _ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩, hi_order := by norm_num }
  rw [endpointRegAny_eq D, endpointReg_eq_integral D ⟨by linarith, by linarith⟩ hint]

end DISFact.DR
