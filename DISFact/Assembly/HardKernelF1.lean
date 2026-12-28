import DISFact.Assembly.HardKernelQuark
import DISFact.Assembly.HolderPairing

/-!
# [P4.h14.e] The one-loop quark kernel of `F₁` at finite `ε` and its limit

`K₁(ε) = ½ K₂(ε) − L_ε(z)`, with `K₂` the kernel of `F₂/x` [P4.h14.d] and the regular term
`L_ε(z) = C_F S_ε μ_r^{2ε} (Q²)^{−ε} ((1 − z)/z)^{−ε} 4(1 − ε) z Γ(2 − ε)Γ(1 − ε)/Γ(3 − 2ε)`, which has no pole:
`L_0 = 2 C_F z`. The limit `½ C₂ − 2 C_F z` is the relation of Collins (9.47). `hardKernel i` collects both structure
functions. Nothing here evaluates graphs (`HardKernelF1Value.lean` does).
-/

namespace DISFact

open Filter Topology MeasureTheory Set

namespace HardKernel

/-- **[P4.h14.e1]** The `ε`-dependent constant of the regular `F₁` term, `4(1 − ε) Γ(2 − ε)Γ(1 − ε)/Γ(3 − 2ε)`. -/
noncomputable def longCoef (ε : ℂ) : ℂ :=
  4 * (1 - ε) * (Complex.Gamma (2 - ε) * Complex.Gamma (1 - ε) / Complex.Gamma (3 - 2 * ε))

/-- **[P4.h14.e2]** The regular term `L_ε(z)` of the `F₁` kernel, with the powers combined to `exp(ε L)`
([P4.h14.d13]). -/
noncomputable def longKernel (μr Q2 : ℝ) (ε : ℂ) (z : ℝ) : ℂ :=
  FR.CF * msbarFactor ε * Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) * longCoef ε * z

/-- **[P4.h14.e3]** `longCoef` is continuous at `0` with value `2`. -/
theorem continuousAt_longCoef : ContinuousAt longCoef 0 ∧ longCoef 0 = 2 := by
  have hG : ∀ a b : ℂ, 0 < a.re → ContinuousAt (fun ε : ℂ => Complex.Gamma (a - b * ε)) 0 := by
    intro a b ha
    have h1 : ContinuousAt Complex.Gamma (a - b * 0) := by
      refine (Complex.differentiableAt_Gamma _ fun m h => ?_).continuousAt
      have h' := congrArg Complex.re h
      simp at h'
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have h2 : ContinuousAt (fun ε : ℂ => a - b * ε) 0 := by fun_prop
    exact ContinuousAt.comp (f := fun ε : ℂ => a - b * ε) h1 h2
  have g3 : Complex.Gamma (3 - 2 * 0) ≠ 0 := by
    rw [mul_zero, sub_zero]
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h2 := hG 2 1 (by norm_num)
  have h1 := hG 1 1 (by norm_num)
  have h3 := hG 3 2 (by norm_num)
  simp only [one_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · unfold longCoef
    exact ContinuousAt.mul (by fun_prop) ((h2.mul h1).div h3 g3)
  · have e2 : Complex.Gamma 2 = 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
    have e3 : Complex.Gamma 3 = 2 := by
      rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one 2 two_ne_zero, e2, mul_one]
    simp only [longCoef, sub_zero, mul_zero, e2, e3, Complex.Gamma_one]
    norm_num

/-- **[P4.h14.e4]** `L_ε(z) → 2 C_F z`. -/
theorem tendsto_longKernel (μr Q2 z : ℝ) :
    Tendsto (fun ε => longKernel μr Q2 ε z) (𝓝[≠] 0) (𝓝 (2 * FR.CF * z)) := by
  have hE : ContinuousAt (fun ε : ℂ => Complex.exp (ε * (kernelLog μr Q2 z : ℝ))) 0 := by fun_prop
  have hE' := hE.tendsto
  simp only [zero_mul, Complex.exp_zero] at hE'
  have hC := continuousAt_longCoef.1.tendsto
  rw [continuousAt_longCoef.2] at hC
  have h := ((((tendsto_const_nhds (x := FR.CF)).mul tendsto_msbarFactor_zero).mul hE').mul hC).mul_const (z : ℂ)
  have he : FR.CF * 1 * 1 * 2 * (z : ℂ) = 2 * FR.CF * z := by ring
  rw [he] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **[P4.h14.e5] Majorant of the regular term:** `‖L_ε(z)‖ ≤ M z^{−s}(1 − z)^{−1−s} · (1 − z)` on `(0, 1)`, near
`ε = 0`. -/
theorem exists_longKernel_bound (μr Q2 : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖longKernel μr Q2 ε z‖ ≤ M * (z ^ (-s) * (1 - z) ^ (-1 - s)) * (1 - z) ^ (1 : ℝ) := by
  have hev : ∀ {g : ℂ → ℂ}, ContinuousAt g 0 → ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖g ε‖ ≤ ‖g 0‖ + 1 := fun hg =>
    nhdsWithin_le_nhds ((hg.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h)
  have hS : ContinuousAt msbarFactor 0 := by
    have h1 : msbarFactor 0 = 1 := by simp [msbarFactor]
    rw [ContinuousAt, h1]; exact tendsto_msbarFactor_zero
  set A : ℝ := Real.exp (s * |2 * Real.log μr - Real.log Q2|) with hA
  refine ⟨‖FR.CF‖ * (‖msbarFactor 0‖ + 1) * A * (‖longCoef 0‖ + 1), by positivity, ?_⟩
  filter_upwards [eventually_norm_lt hs, hev hS, hev continuousAt_longCoef.1] with ε h1 hSε hCε z hz
  have hz1 : 0 < 1 - z := sub_pos.2 hz.2
  have hexp : ‖Complex.exp (ε * (kernelLog μr Q2 z : ℝ))‖ ≤ A * (z ^ (-s) * (1 - z) ^ (-s)) := by
    refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.2 ?_).trans (exp_abs_kernelLog_le hs.le hz))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have hzn : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hz.1.le]; exact hz.2.le
  have hpow : (1 - z) ^ (-1 - s) * (1 - z) ^ (1 : ℝ) = (1 - z) ^ (-s) := by
    rw [← Real.rpow_add hz1]; congr 1; ring
  have hW : 0 ≤ z ^ (-s) * (1 - z) ^ (-s) :=
    mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg hz1.le _)
  unfold longKernel
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ ‖FR.CF‖ * (‖msbarFactor 0‖ + 1) * (A * (z ^ (-s) * (1 - z) ^ (-s))) * (‖longCoef 0‖ + 1) * 1 := by
        gcongr
    _ = ‖FR.CF‖ * (‖msbarFactor 0‖ + 1) * A * (‖longCoef 0‖ + 1) * (z ^ (-s) * (1 - z) ^ (-s)) := by ring
    _ = _ := by rw [← hpow]; ring

/-- **[P4.h14.e6]** The regular term is measurable in `z`. -/
theorem measurable_longKernel (μr Q2 : ℝ) (ε : ℂ) : Measurable (longKernel μr Q2 ε) := by
  have hl : Measurable fun z : ℝ => kernelLog μr Q2 z := by unfold kernelLog; fun_prop
  unfold longKernel
  fun_prop

/-- **[P4.h14.e7] The one-loop quark kernel at finite `ε`** (order `a_s`, divided by `e_f²` and by the weight
[G.3a]): [P4.h14.d] for `F₂`; for `F₁` half of it minus the regular term [P4.h14.e2]. Used only in proofs. -/
noncomputable def hardKernel : StructFn → ℝ → ℝ → ℝ → ℂ → CoeffFn
  | .F1, μr, μf, Q2, ε => ⟨(quarkKernel μr μf Q2 ε).delta / 2, fun z => (quarkKernel μr μf Q2 ε).plus z / 2,
      fun z => -longKernel μr Q2 ε z⟩
  | .F2, μr, μf, Q2, ε => quarkKernel μr μf Q2 ε

/-- **[P4.h14.e8]** The limit of the kernel, `lf = ln(Q²/μ_f²)`: [P4.h14.d15] for `F₂`, and
`C₁ = ½ C₂ − 2 C_F z` for `F₁`. -/
noncomputable def hardLimit : StructFn → ℝ → CoeffFn
  | .F1, lf => ⟨0, fun z => (quarkLimit lf).plus z / 2, fun z => -(2 * FR.CF * z)⟩
  | .F2, lf => quarkLimit lf

/-- **[P4.h14.e9]** Majorant of the plus part, `F₁` and `F₂` ([P4.h14.d21]). -/
theorem exists_hardKernel_bound (i : StructFn) {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖(hardKernel i μr μf Q2 ε).plus z‖ ≤ M * (z ^ (-s) * (1 - z) ^ (-1 - s)) := by
  obtain ⟨M, hM, hb⟩ := exists_quarkKernel_bound hμ hμf hQ hs hs1
  refine ⟨M, hM, hb.mono fun ε h z hz => ?_⟩
  cases i
  · refine le_trans ?_ (h z hz)
    simp only [hardKernel, norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg ((quarkKernel μr μf Q2 ε).plus z)]
  · exact h z hz

/-- **[P4.h14.e10]** Pointwise limits of the plus and the regular part on `(0, 1)`. -/
theorem tendsto_hardKernel (i : StructFn) {μr μf Q2 z : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => (hardKernel i μr μf Q2 ε).plus z) (𝓝[≠] 0)
        (𝓝 ((hardLimit i (Real.log (Q2 / μf ^ 2))).plus z)) ∧
      Tendsto (fun ε => (hardKernel i μr μf Q2 ε).reg z) (𝓝[≠] 0)
        (𝓝 ((hardLimit i (Real.log (Q2 / μf ^ 2))).reg z)) := by
  have h := tendsto_quarkKernel_plus hμ hμf hQ hz
  cases i
  · exact ⟨h.div_const 2, (tendsto_longKernel μr Q2 z).neg⟩
  · exact ⟨h, tendsto_const_nhds⟩

/-- **[P4.h14.e11]** The `δ` coefficient vanishes near `ε = 0`. -/
theorem eventually_hardKernel_delta (i : StructFn) (μr μf : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (hardKernel i μr μf Q2 ε).delta = 0 := by
  filter_upwards [self_mem_nhdsWithin, eventually_norm_lt (half_pos one_pos)] with ε h0 h1
  have h := quarkKernel_delta μr μf hQ h0 h1
  cases i
  · simp only [hardKernel, h, zero_div]
  · exact h

/-- **[P4.h14.e12]** The limit coefficient is regular ([R.5a]). -/
theorem hardLimit_regular (i : StructFn) {μf Q2 : ℝ} (hμf : 0 < μf) (hQ : 0 < Q2) :
    (hardLimit i (Real.log (Q2 / μf ^ 2))).Regular := by
  have h := quarkLimit_regular hμf hQ
  cases i
  · refine ⟨fun δ hδ => Integrable.div_const (h.plus_int δ hδ) 2, ?_, fun δ _ => ?_⟩
    · have h2 := Integrable.div_const h.plus_weighted 2
      simp only [mul_div_assoc] at h2
      exact h2
    · exact Continuous.integrableOn_Icc (by simp only [hardLimit]; fun_prop)
  · exact h

/-- **[P4.h14.e13]** Majorant of the limit coefficient's plus part. -/
theorem exists_hardLimit_bound (i : StructFn) {μf Q2 : ℝ} (hμf : 0 < μf) (hQ : 0 < Q2) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖(hardLimit i (Real.log (Q2 / μf ^ 2))).plus z‖ ≤ M * (z ^ (-s) * (1 - z) ^ (-1 - s)) := by
  obtain ⟨M, hM, hb⟩ := exists_hardKernel_bound i one_pos hμf hQ hs hs1
  exact ⟨M, hM, fun z hz => le_of_tendsto (tendsto_hardKernel i one_pos hμf hQ hz).1.norm
    (hb.mono fun _ h => h z hz)⟩

/-- **[P4.h14.e14]** Majorant and measurability of the regular part, `F₁` and `F₂`. -/
theorem exists_hardKernel_reg_bound (i : StructFn) (μr μf Q2 : ℝ) {s : ℝ} (hs : 0 < s) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖(hardKernel i μr μf Q2 ε).reg z‖ ≤ M * (z ^ (-s) * (1 - z) ^ (-1 - s)) * (1 - z) ^ (1 : ℝ)) ∧
    ∀ ε, AEStronglyMeasurable (hardKernel i μr μf Q2 ε).reg (volume.restrict (Ioc 0 1)) := by
  cases i
  · obtain ⟨M, hM, hb⟩ := exists_longKernel_bound μr Q2 hs
    refine ⟨⟨M, hM, hb.mono fun ε h z hz => ?_⟩, fun ε => (measurable_longKernel μr Q2 ε).neg.aestronglyMeasurable⟩
    simp only [hardKernel, norm_neg]
    exact h z hz
  · refine ⟨⟨0, le_rfl, Eventually.of_forall fun ε z _ => ?_⟩, fun ε => aestronglyMeasurable_const⟩
    simp [hardKernel, quarkKernel]

/-- **[P4.h14.e15]** The kernel's plus part is measurable near `ε = 0`. -/
theorem aestronglyMeasurable_hardKernel_plus (i : StructFn) {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf)
    (hQ : 0 < Q2) : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      AEStronglyMeasurable (hardKernel i μr μf Q2 ε).plus (volume.restrict (Ioc 0 1)) := by
  filter_upwards [aestronglyMeasurable_quarkKernel_plus hμ hμf hQ] with ε h
  cases i
  · have h2 := h.mul_const (2 : ℂ)⁻¹
    simpa only [hardKernel, div_eq_mul_inv] using h2
  · exact h

/-- **[P4.h14.e16] The limit predicate for the kernel**, `F₁` and `F₂`: the pairing with the finite-`ε` kernel
satisfies [A.1f] with the textbook coefficient [P4.h14.e8]. -/
theorem isCoeffLimit_hardKernel (i : StructFn) {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) :
    IsCoeffLimit (fun ε φ x => conv (hardKernel i μr μf Q2 ε) φ x)
      (hardLimit i (Real.log (Q2 / μf ^ 2))) := by
  obtain ⟨M, hM, hb⟩ := exists_hardKernel_bound i hμ hμf hQ (s := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨⟨N, hN, hr⟩, hrm⟩ := exists_hardKernel_reg_bound i μr μf Q2 (s := 1 / 2) (by norm_num)
  refine isCoeffLimit_of_dominated (K := hardKernel i μr μf Q2)
    (hardLimit_regular i hμf hQ) (fun φ _ x _ => Eventually.of_forall fun ε => rfl) ?_
    (aestronglyMeasurable_hardKernel_plus i hμ hμf hQ) (fun z hz => (tendsto_hardKernel i hμ hμf hQ hz).1) hb
    (fun x hx => (integrableOn_majorant hx (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) M).1)
    (fun x hx => (integrableOn_majorant hx (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) M).2)
    (Eventually.of_forall hrm) (fun z hz => (tendsto_hardKernel i hμ hμf hQ hz).2) hr
    (fun x hx => (integrableOn_majorant hx (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) N).2)
  have hd : (hardLimit i (Real.log (Q2 / μf ^ 2))).delta = 0 := by cases i <;> rfl
  rw [hd]
  exact tendsto_const_nhds.congr' ((eventually_hardKernel_delta i μr μf hQ).mono fun _ h => h.symm)

/-- **[P4.h14.e] The kernel against the tree PDF**, `F₁` and `F₂`: for a target obeying H3, a quark or antiquark
flavour and `x ∈ (0, 1)`, `(K_ε ⊗ f⁰)(x)` tends to the textbook coefficient convolved with `f⁰`. For `F₂` this is
[P4.h14.d26]. -/
theorem tendsto_conv_hardKernel_treePdf (i : StructFn) {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool)
    {μr μf Q2 x : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => conv (hardKernel i μr μf Q2 ε)
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x) (𝓝[≠] 0)
      (𝓝 (conv (hardLimit i (Real.log (Q2 / μf ^ 2)))
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x)) := by
  obtain ⟨α, hα, hα1, hf⟩ := exists_treePdf_holderAt ren hren T hT
  obtain ⟨F, L, hL, hF, hH, hc⟩ := hf f anti μf μr x hx
  have hs : 0 < α / 2 := half_pos hα
  obtain ⟨M, hM, hb⟩ := exists_hardKernel_bound i hμ hμf hQ hs (by linarith)
  obtain ⟨⟨N, hN, hr⟩, hrm⟩ := exists_hardKernel_reg_bound i μr μf Q2 hs
  obtain ⟨i1, i2⟩ := integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < α) M
  refine tendsto_conv_of_dominated hx hα hα1 hL hc hF hH ?_
    (aestronglyMeasurable_hardKernel_plus i hμ hμf hQ) (fun z hz => (tendsto_hardKernel i hμ hμf hQ hz).1)
    hb i1 i2 (Eventually.of_forall hrm) (fun z hz => (tendsto_hardKernel i hμ hμf hQ hz).2) hr
    (integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < 1) N).2
  have hd : (hardLimit i (Real.log (Q2 / μf ^ 2))).delta = 0 := by cases i <;> rfl
  rw [hd]
  exact tendsto_const_nhds.congr' ((eventually_hardKernel_delta i μr μf hQ).mono fun _ h => h.symm)

/-- **[P4.h14.f9] The chosen coefficient against the tree PDF.** If the textbook coefficient [P4.h14.e8] satisfies
the limit predicate [A.1f] of an `ε`-pairing `pair`, then the coefficient chosen in [A.1h] for `pair` has the
textbook convolution with the tree PDF of a target obeying H3. Input of [P4.h14.g], where `pair` is the subtracted
pairing [A.1e] and the hypothesis has to be proved. -/
theorem conv_chooseCoeff_hardLimit_treePdf (i : StructFn) {th : QCDTheory} {D : DimReg}
    (ren : MSbarScheme th D) (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (f : Fin th.nf) (anti : Bool) {pair : ℂ → (ℝ → ℂ) → ℝ → ℂ} {μr μf mf Q2 x : ℝ} (hmf : 0 < mf)
    (hQ : 0 < Q2) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : IsCoeffLimit pair (hardLimit i (Real.log (Q2 / mf ^ 2)))) :
    conv (chooseCoeff (IsCoeffLimit pair))
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x =
      conv (hardLimit i (Real.log (Q2 / mf ^ 2)))
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x := by
  obtain ⟨α, hα, hα1, hf⟩ := exists_treePdf_holderAt ren hren T hT
  obtain ⟨F, L, hL, hF, hH, hc⟩ := hf f anti μf μr x hx
  have hs : 0 < α / 2 := half_pos hα
  obtain ⟨M, -, hb⟩ := exists_hardLimit_bound i hmf hQ hs (by linarith)
  exact conv_chooseCoeff_eq h hx hα hα1 hL hc hF hH hb
    (integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < α) M).2

end HardKernel

end DISFact
