import DISFact.Assembly.HardKernelVertexEtaPow
import DISFact.Assembly.HardKernelVertexRight

/-!
# The virtual vertex at finite `i0 = η` and its limit (P4.h13.reg.e)

At finite `η` the `l⁻` residue and the transverse integral give, with `a = −iη` left of the cut and `a = +iη` right of
it, `Δ = x (1 − x) Q²`: `π^{1−ε} Γ(ε) [n₁ a^{−ε} − n₂ (Δ + a)^{−ε}]/Δ`,
`n₁ = −Q² (1 − x)² + ε a (1 − x)`, `n₂ = n₁ + (1 − x + ε) Δ`. For `−1 < Re ε < 0` this is bounded by
`C (x (1 − x))^{−Re ε − 1}` uniformly in `η`, and the `x` integral tends to that of [G.37.V2].
-/

namespace DISFact.HardKernelReal

open Complex Filter Topology MeasureTheory Set

/-- **[P4.h13.reg.e2c]** Numerator at the pole `l_T² = −a`; `q = Q²`. -/
noncomputable def vertexN1 (q : ℝ) (ε a : ℂ) (x : ℝ) : ℂ := -(q : ℂ) * (1 - x) ^ 2 + ε * a * (1 - x)

/-- **[P4.h13.reg.e2c]** Numerator at the pole `l_T² = −a − Δ`. -/
noncomputable def vertexN2 (q : ℝ) (ε a : ℂ) (x : ℝ) : ℂ :=
  vertexN1 q ε a x + (1 - x + ε) * ((x * (1 - x) * q : ℝ) : ℂ)

/-- **[P4.h13.reg.e2d]** The `x` integrand at finite `i0`, without the factor `π^{1−ε} Γ(ε)`. -/
noncomputable def vertexEta (q : ℝ) (ε a : ℂ) (x : ℝ) : ℂ :=
  (vertexN1 q ε a x * a ^ (-ε) - vertexN2 q ε a x * (((x * (1 - x) * q : ℝ) : ℂ) + a) ^ (-ε)) /
    ((x * (1 - x) * q : ℝ) : ℂ)

/-- **[P4.h13.reg.e2e]** The constant of the uniform bound. -/
noncomputable def vertexEtaBound (q : ℝ) (ε : ℂ) : ℝ :=
  (q + 1 + ‖ε‖) * (4 + q + ‖-ε‖) * Real.exp (Real.pi * |(-ε).im|)

/-- **[P4.h13.reg.e2] Bound of the `x` integrand, uniform in `η`:** for `−1 < Re ε < 0`, `Re a ≥ 0`, `‖a‖ ≤ 1`. The
relation `n₁ − n₂ = O(Δ)` holds: `n₂ − n₁ = (1 − x + ε) Δ`. -/
theorem norm_vertexEta_le {q : ℝ} (hq : 0 < q) {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) {a : ℂ}
    (ha : 0 ≤ a.re) (ha1 : ‖a‖ ≤ 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖vertexEta q ε a x‖ ≤ vertexEtaBound q ε * (x * (1 - x) * q) ^ (-ε.re - 1) := by
  have hx0 := hx.1
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hΔ : 0 < x * (1 - x) * q := by positivity
  have hD : x * (1 - x) * q ≤ q := by
    have : x * (1 - x) ≤ 1 := by nlinarith
    nlinarith
  have n1x : ‖(1 - (x : ℂ))‖ ≤ 1 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg h1x.le]
    linarith
  have hn₁ : ‖vertexN1 q ε a x‖ ≤ q + 1 + ‖ε‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg hq.le]
    have e1 : q * ‖(1 - (x : ℂ))‖ ^ 2 ≤ q * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) n1x) hq.le
    have e2 : ‖ε‖ * ‖a‖ * ‖(1 - (x : ℂ))‖ ≤ ‖ε‖ * 1 * 1 := by gcongr
    linarith
  have hn : ‖vertexN1 q ε a x - vertexN2 q ε a x‖ ≤ (q + 1 + ‖ε‖) * (x * (1 - x) * q) := by
    rw [vertexN2, sub_add_cancel_left, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hΔ.le]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) hΔ.le
    linarith
  have h := norm_region_integrand_le (s := -ε) (by simpa) (by rw [neg_re]; linarith) ha ha1 hΔ hD hn₁ hn
  simpa only [vertexEta, vertexEtaBound, neg_re] using h

/-- **[P4.h13.reg.e3a]** Pointwise limit `a → 0` in `Re a ≥ 0`. -/
theorem continuousAt_vertexEta {q : ℝ} (hq : 0 < q) {ε : ℂ} (h0 : ε.re < 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun a => vertexEta q ε a x) 0 := by
  have hΔ : 0 < x * (1 - x) * q := mul_pos (mul_pos hx.1 (sub_pos.2 hx.2)) hq
  have hs : 0 < (-ε).re := by simpa
  have c1 : ContinuousAt (fun a : ℂ => a ^ (-ε)) 0 :=
    continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) hs
  have c2 : ContinuousAt (fun a : ℂ => (((x * (1 - x) * q : ℝ) : ℂ) + a) ^ (-ε)) 0 := by
    refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    rw [add_zero]; exact ofReal_mem_slitPlane.2 hΔ
  have c3 : ContinuousAt (fun a => vertexN1 q ε a x) 0 := by unfold vertexN1; fun_prop
  have c4 : ContinuousAt (fun a => vertexN2 q ε a x) 0 := by unfold vertexN2; fun_prop
  exact ((c3.mul c1).sub (c4.mul c2)).div_const _

/-- **[P4.h13.reg.e3b]** Measurability in `x`. -/
theorem measurable_vertexEta (q : ℝ) (ε a : ℂ) : Measurable (vertexEta q ε a) := by
  unfold vertexEta vertexN2 vertexN1
  fun_prop

/-- **[P4.h13.reg.e3] Dominated convergence:** for `−1 < Re ε < 0` the `x` integral at finite `i0` tends to the one at `0`,
for `a → 0` in the half-plane `Re a ≥ 0`. -/
theorem tendsto_integral_vertexEta {q : ℝ} (hq : 0 < q) {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    Tendsto (fun a => ∫ x in Ioo (0 : ℝ) 1, vertexEta q ε a x) (𝓝[{a : ℂ | 0 ≤ a.re}] 0)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, vertexEta q ε 0 x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => vertexEtaBound q ε * (x * (1 - x) * q) ^ (-ε.re - 1))
    (Eventually.of_forall fun a => (measurable_vertexEta q ε a).aestronglyMeasurable) ?_
    ((integrableOn_rpow_endpoint (by linarith) hq).const_mul _) ?_
  · have hb : ∀ᶠ a : ℂ in 𝓝[{a : ℂ | 0 ≤ a.re}] 0, ‖a‖ ≤ 1 :=
      nhdsWithin_le_nhds (by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with a h
        simpa using h)
    filter_upwards [hb, self_mem_nhdsWithin] with a ha1 ha
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx =>
      norm_vertexEta_le hq h0 h1 ha ha1 hx)
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx =>
      (continuousAt_vertexEta hq h0 hx).tendsto.mono_left nhdsWithin_le_nhds)

/-- **[P4.h13.reg.e4a]** At `a = 0` the integrand is that of [G.37.V2]. -/
theorem vertexXIntegrand_eq_vertexEta {q : ℝ} (hq : 0 < q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : PartonicV.vertexXIntegrand radialDimReg q ε x =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * vertexEta q ε 0 x := by
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1xne : (1 - (x : ℂ)) ≠ 0 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1x.ne'
  have hsplit : ((x * (1 - x) * q : ℝ) : ℂ) ^ (-ε) =
      (x : ℂ) ^ (-ε) * (1 - (x : ℂ)) ^ (-ε) * (q : ℂ) ^ (-ε) := by
    rw [ofReal_mul (x * (1 - x)) q, mul_cpow_ofReal_nonneg (mul_pos hx.1 h1x).le hq.le,
      ofReal_mul x (1 - x), mul_cpow_ofReal_nonneg hx.1.le h1x.le]
    push_cast; ring
  rw [PartonicV.vertexXIntegrand_radialDimReg hq h0 h1 hx, vertexEta, vertexN2, vertexN1, zero_cpow (neg_ne_zero.2 h0),
    add_zero, hsplit, show -ε - 1 = -ε + -1 by ring, cpow_add _ _ hxne, cpow_neg_one,
    show (2 : ℂ) - ε - 1 = -ε + 1 by ring, cpow_add _ _ hxne, cpow_one, show (1 : ℂ) - ε - 1 = -ε by ring]
  push_cast
  field_simp
  ring

/-- **[P4.h13.reg.e4] The `x` integral at `η = 0` is the continued endpoint integral** of [G.37.V6], for `‖ε‖ < 1`,
`Re ε < 0`. -/
theorem integral_vertexXIntegrand {q : ℝ} (hq : 0 < q) {ε : ℂ} (h0 : ε.re < 0) (h1 : ‖ε‖ < 1) :
    ∫ x in Ioo (0 : ℝ) 1, PartonicV.vertexXIntegrand radialDimReg q ε x =
      DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg q) 1 ε := by
  have hε : ε ≠ 0 := fun h => by simp [h] at h0
  have hb : ∀ u v : ℂ, 0 < u.re → 0 < v.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) (Ioo 0 1) ∧
        ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) =
          Gamma u * Gamma v / Gamma (u + v) := by
    intro u v hu hv
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (betaIntegral_convergent hu hv), ?_⟩
    have hG : Gamma (u + v) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos hu hv)
    rw [Gamma_mul_Gamma_eq_betaIntegral hu hv, mul_div_cancel_left₀ _ hG, betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  obtain ⟨i1, v1⟩ := hb (-ε) (1 - ε) (by simpa) (by simp; linarith)
  obtain ⟨i2, v2⟩ := hb (1 - ε) (1 - ε) (by simp; linarith) (by simp; linarith)
  obtain ⟨i3, v3⟩ := hb (2 - ε) (1 - ε) (by simp; linarith) (by simp; linarith)
  have i12 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-ε - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1) +
      (-(2 + ε)) * ((x : ℂ) ^ ((1 - ε) - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1))) (Ioo 0 1) :=
    i1.add (i2.const_mul _)
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx => PartonicV.vertexXIntegrand_radialDimReg hq hε h1 hx,
    integral_const_mul, integral_add i12 i3, integral_add i1 (i2.const_mul _),
    integral_const_mul, v1, v2, v3, PartonicV.endpointDR_vertexXIntegrand hq hε h1]
  rw [show -ε + (1 - ε) = 1 - 2 * ε by ring, show 1 - ε + (1 - ε) = 2 - 2 * ε by ring,
    show 2 - ε + (1 - ε) = 3 - 2 * ε by ring]
  ring

/-- **[P4.h13.reg.e5a]** The value `a = −iη` left of the cut, `a = +iη` right of it. -/
theorem etaShift_facts (s : Bool) {η : ℝ} (hη : 0 < η) :
    (-(sgI s * η)).re = 0 ∧ (-(sgI s * η)).im ≠ 0 := by
  cases s <;> simp [sgI, hη.ne']

set_option maxHeartbeats 800000 in
/-- **[P4.h13.reg.e5b] The `l⁻` integral at finite `η`** [P4.h13.u8], in partial-fraction form, on either side of the cut:
`w = R + a`, `a = ∓iη`. -/
theorem integral_vertexM (s : Bool) {Q x : ℝ} (R : ℝ) (hQ : 0 < Q) (hx : x ∈ Ioo (0 : ℝ) 1) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) : ∫ lm : ℝ, vertexM s Q x R ε η lm =
      -8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
        (-(vertexN2 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)) /
            ((R : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + -(sgI s * η))) +
          vertexN1 (Q ^ 2) ε (-(sgI s * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) / ((R : ℂ) + -(sgI s * η))) := by
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h1x : (1 - (x : ℂ)) ≠ 0 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast (sub_pos.2 hx.2).ne'
  have hx1 : ((x : ℂ) - 1) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h1x
  have main : ∀ ε : ℂ, ∫ lm : ℝ, vertexMinus Q x R ε η lm =
      -8 * Real.pi * I * Q ^ 2 * (1 - ε) *
        (-(vertexN2 (Q ^ 2) ε (-(I * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)) /
            ((R : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + -(I * η))) +
          vertexN1 (Q ^ 2) ε (-(I * η)) x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) / ((R : ℂ) + -(I * η))) := by
    intro ε
    rw [integral_vertexMinus hQ hx.1 hx.2 ε hη, vertexResidue, vertexN2, vertexN1]
    have w1 : (R : ℂ) - η * I ≠ 0 := fun h => hη.ne' (by simpa using congrArg Complex.im h)
    have w2 : (R : ℂ) + x * (1 - x) * Q ^ 2 - η * I ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      rw [show (R : ℂ) + x * (1 - x) * Q ^ 2 - η * I = ((R + x * (1 - x) * Q ^ 2 : ℝ) : ℂ) - η * I by push_cast; ring] at h'
      simp only [sub_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_im, mul_zero, mul_one] at h'
      exact hη.ne' (by linarith)
    have d1 : ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - ((R : ℂ) - η * I) / (2 * x) =
        ((R : ℂ) - η * I) / (2 * x * (x - 1)) := by
      push_cast; field_simp; ring
    have d2 : ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * x) =
        ((R : ℂ) + x * (1 - x) * Q ^ 2 - η * I) / (2 * x * (x - 1)) := by
      push_cast; field_simp; ring
    rw [d1, d2]
    have e1 : (R : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + -(I * η)) = (R : ℂ) + x * (1 - x) * Q ^ 2 - η * I := by
      push_cast; ring
    have e2 : (R : ℂ) + -(I * η) = R - η * I := by ring
    rw [e1, e2]
    have eR : (R : ℂ) = (R - η * I) + η * I := by ring
    have e3 : (R : ℂ) + x * (1 - x) * Q ^ 2 - η * I = (R - η * I) + x * (1 - x) * Q ^ 2 := by ring
    rw [e3] at w2 ⊢
    push_cast
    generalize (R : ℂ) - η * I = w at *
    rw [eR]
    obtain ⟨u, hu⟩ : ∃ u, u = w + (x : ℂ) * (1 - x) * Q ^ 2 := ⟨_, rfl⟩
    rw [← hu] at w2 ⊢
    field_simp
    rw [hu]
    ring
  cases s
  · have h := congrArg (starRingEnd ℂ) (main ((starRingEnd ℂ) ε))
    rw [← integral_conj] at h
    simp only [vertexM, Bool.false_eq_true, ite_false]
    rw [h]
    have h8 : (starRingEnd ℂ) (8 : ℂ) = 8 := map_ofNat _ 8
    simp [sgI, vertexN1, vertexN2, h8]
  · simpa only [vertexM, sgI, ite_true] using main ε

/-- **[P4.h13.reg.e5c] Two tadpoles with complex masses** `a`, `b` in the slit plane, at `2 − 2ε` dimensions. -/
theorem radialDimReg_two_tadpoles {a b : ℂ} (ha : a ∈ slitPlane) (hb : b ∈ slitPlane) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (A B : ℂ) :
    radialDimReg.integral (FR.transverseDim ε) 0
        (fun _ ρ => A / (((ρ ^ 2 : ℝ) : ℂ) + b) + B / (((ρ ^ 2 : ℝ) : ℂ) + a)) =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (A * b ^ (-ε) + B * a ^ (-ε)) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hs : FR.transverseDim ε / 2 = 1 - ε := by simp [FR.transverseDim]; ring
  have hP : FR.transverseDim ε ∉ DR.propagatorPoles 0 1 := by
    simp only [DR.propagatorPoles, mem_ofPred_eq, not_or, add_zero, hs]
    exact ⟨Gamma_ne_zero_of_re_pos (by simp; linarith), by
      rw [show (1 : ℂ) - (1 - ε) = ε by ring]; exact SE.Gamma_ne_zero_of_norm_lt_one h0 h1⟩
  have adm : ∀ {μ : ℂ}, μ ∈ slitPlane → Nonempty (DR.RadialAdmissible (DR.propagatorIntegrandC 0 0 μ 1 0)) :=
    fun hμ => ⟨(DR.propagatorAdmissibleC 0 1 hμ).congr (DR.propagatorIntegrandC_zero_eqOn _ _)⟩
  have admB : Nonempty (DR.RadialAdmissible fun ρ => B * DR.propagatorIntegrandC 0 0 a 1 0 ρ) := by
    obtain ⟨P⟩ := adm ha
    obtain ⟨Z⟩ := DR.nonempty_radialAdmissible_zero
    exact ⟨(Z.addSmul P B).congr fun ρ _ => by simp⟩
  have hn : (DR.propagatorPoles 0 1)ᶜ ∈ 𝓝 (FR.transverseDim ε) :=
    (DR.isClosed_propagatorPoles 0 1).isOpen_compl.mem_nhds hP
  have an : ∀ {μ : ℂ}, μ ∈ slitPlane →
      AnalyticAt ℂ (fun s => radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 μ 1)) (FR.transverseDim ε) := by
    intro μ hμ
    have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) (FR.transverseDim ε) :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
    have hG : Gamma (1 - FR.transverseDim ε / 2) ≠ 0 := by
      rw [hs, show (1 : ℂ) - (1 - ε) = ε by ring]; exact SE.Gamma_ne_zero_of_norm_lt_one h0 h1
    have hv : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * μ ^ (s / 2 - 1))
        (FR.transverseDim ε) :=
      (hpi.mul (DR.analyticAt_Gamma_comp (g := fun s : ℂ => 1 - s / 2) (by fun_prop) hG)).mul
        (analyticAt_const.cpow (by fun_prop) hμ)
    refine hv.congr ?_
    filter_upwards [hn] with z hz
    rw [DR.tadpoleC_apply 1 hμ hz, DR.tadpoleC, Gamma_one, div_one]
  have val : ∀ {μ : ℂ}, μ ∈ slitPlane → radialDimReg.integral (FR.transverseDim ε) 0
      (DR.propagatorIntegrandC 0 0 μ 1) = (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * μ ^ (-ε) := by
    intro μ hμ
    rw [DR.tadpoleC_apply 1 hμ hP, DR.tadpoleC, Gamma_one, div_one, hs, show (1 : ℂ) - (1 - ε) = ε by ring,
      show (1 : ℂ) - ε - 1 = -ε by ring]
  have key := DR.eq_of_codiscrete_of_analyticAt (DR.meromorphicNFOn_radialDimReg 0
      (fun _ ρ => A / (((ρ ^ 2 : ℝ) : ℂ) + b) + B / (((ρ ^ 2 : ℝ) : ℂ) + a)))
    (G := fun s => A * radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 b 1) +
      B * radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 a 1))
    ((analyticAt_const.mul (an hb)).add (analyticAt_const.mul (an ha))) ?_
  · rw [key, val hb, val ha]; ring
  filter_upwards [DR.radialDimReg_zero (fun _ ρ => A / (((ρ ^ 2 : ℝ) : ℂ) + b) + B / (((ρ ^ 2 : ℝ) : ℂ) + a)),
    DR.radialDimReg_zero (DR.propagatorIntegrandC 0 0 b 1),
    DR.radialDimReg_zero (DR.propagatorIntegrandC 0 0 a 1)] with z z0 z1 z2
  refine Eq.trans z0 (Eq.trans ?_ (congrArg₂ (fun u v => A * u + B * v) z1 z2).symm)
  have hc : DR.radialDRAny (fun ρ : ℝ => A / (((ρ ^ 2 : ℝ) : ℂ) + b) + B / (((ρ ^ 2 : ℝ) : ℂ) + a)) =
      DR.radialDRAny fun ρ => A * DR.propagatorIntegrandC 0 0 b 1 0 ρ + B * DR.propagatorIntegrandC 0 0 a 1 0 ρ := by
    refine DR.radialDRAny_congr fun ρ _ => ?_
    simp only [DR.propagatorIntegrandC, cpow_neg_one, add_zero, norm_zero]
    push_cast
    simp only [div_eq_mul_inv]
    ring_nf
  rw [hc, DR.radialDRAny_add_smul (adm hb) admB, DR.radialDRAny_const_mul (adm ha)]
  ring

/-- **[P4.h13.reg.e5] The transverse integral at finite `η`** of the `l⁻` integral [P4.h13.reg.e5b], for `0 < ‖ε‖ < 1`. -/
theorem radialDimReg_vertexM_eta (s : Bool) {Q x : ℝ} (hQ : 0 < Q) (hx : x ∈ Ioo (0 : ℝ) 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) {η : ℝ} (hη : 0 < η) :
    radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => ∫ lm : ℝ, vertexM s Q x (ρ ^ 2) ε η lm) =
      -8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε) *
        vertexEta (Q ^ 2) ε (-(sgI s * η)) x := by
  obtain ⟨hr, hi⟩ := etaShift_facts s hη
  set a : ℂ := -(sgI s * η) with ha
  set K : ℂ := -8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) with hK
  have ha' : a ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hi)
  have hb' : ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + a ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (by rwa [add_im, ofReal_im, zero_add]))
  rw [SE.radialDimReg_zero_congr_eq (g := fun _ ρ =>
    (K * -(vertexN2 (Q ^ 2) ε a x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ))) /
        (((ρ ^ 2 : ℝ) : ℂ) + (((x * (1 - x) * Q ^ 2 : ℝ) : ℂ) + a)) +
      (K * (vertexN1 (Q ^ 2) ε a x / ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ))) / (((ρ ^ 2 : ℝ) : ℂ) + a)) ?_,
    radialDimReg_two_tadpoles ha' hb' h0 h1, vertexEta]
  · ring
  · intro ρ _
    dsimp only
    rw [integral_vertexM s (ρ ^ 2) hQ hx ε hη]
    ring

/-- **[P4.h13.reg.e] The virtual vertex at finite `i0 = η` tends to the form factor's `x` integral.** For `‖ε‖ < 1`,
`Re ε < 0`: the `l⁺` integral (`x = l⁺/k⁺`, Lebesgue) of the transverse integral of the `l⁻` integral at finite `η`
tends for `η → 0⁺` to the partonic value, where the limit is taken first [P4.h13.u29]. -/
theorem tendsto_integral_vertexM (s : Bool) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h0 : ε.re < 0) (h1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ x in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 0
        (fun _ ρ => ∫ lm : ℝ, vertexM s Q x (ρ ^ 2) ε η lm)) (𝓝[>] 0)
      (𝓝 (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) *
        DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg (Q ^ 2)) 1 ε)) := by
  have hε : ε ≠ 0 := fun h => by simp [h] at h0
  have hq : 0 < Q ^ 2 := pow_pos hQ 2
  have hre : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have ht : Tendsto (fun η : ℝ => -(sgI s * η)) (𝓝[>] 0) (𝓝[{a : ℂ | 0 ≤ a.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun η : ℝ => -(sgI s * (η : ℂ)) := by fun_prop
      exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (etaShift_facts s hη).1.ge
  have h := ((tendsto_integral_vertexEta hq h0 hre).comp ht).const_mul
    (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε))
  rw [← integral_vertexXIntegrand hq h0 h1,
    setIntegral_congr_fun measurableSet_Ioo fun x hx => vertexXIntegrand_eq_vertexEta hq hε h1 hx,
    integral_const_mul, ← mul_assoc]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [Function.comp_apply, ← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioo fun x hx => radialDimReg_vertexM_eta s hQ hx hε h1 hη).symm

/-- **[P4.h13.reg.e6]** The same limit in terms of `F_V` [G.37.V6]. -/
theorem tendsto_vertexFormFactor (s : Bool) (μ : ℝ) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h0 : ε.re < 0) (h1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => 2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF *
        ∫ x in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 0
          (fun _ ρ => ∫ lm : ℝ, vertexM s Q x (ρ ^ 2) ε η lm)) (𝓝[>] 0)
      (𝓝 (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε) * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  have h := (tendsto_integral_vertexM s hQ h0 h1).const_mul
    (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)
  convert h using 2
  rw [PartonicV.vertexFormFactor]
  ring

end DISFact.HardKernelReal
