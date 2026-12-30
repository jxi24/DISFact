import DISFact.Assembly.NonVacuityVertexVirtAna

/-!
# [P5.V.1.X6] The exact virtual vertex cut: explicit poles times functions analytic at `0`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.h50]** The four families are measurable. -/
theorem measurable_fams (hG : StruckDens G M L) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) :
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famJ G A B Pp Pm X qm ε q.1 q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) ∧
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 := by
  obtain ⟨mg, mN, m2, m3, m5, m6, -, dL, dH⟩ := measurable_parts hG A B Pp Pm X qm ε
  have n0 := (mN (fun q => ((q.2.1 * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).1
  have n1 := (mN (fun q => (((q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * q.2.1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).1
  have n4 := (mN (fun q => (((q.2.2 * (1 - X * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * 1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).2
  have pw : ∀ {Δ : LF.Momentum × (ℝ × ℝ) → ℝ} (w : ℂ), Measurable Δ → Measurable fun q => (Δ q : ℂ) ^ w := fun {Δ} w h =>
    (measurable_ofReal.comp h).pow_const w
  have hset : MeasurableSet {q : LF.Momentum × (ℝ × ℝ) | 0 < q.1.1 - X} := measurableSet_lt measurable_const (by fun_prop)
  have mv : Measurable fun q : LF.Momentum × (ℝ × ℝ) => vDens G X qm q.1 := Measurable.ite hset mg measurable_const
  have a1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.2.1 * q.1.1⁻¹ / 2 : ℝ) : ℂ) := by fun_prop
  have t2 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((‖q.1.2‖ ^ 2 : ℝ) : ℂ) / 2 := by fun_prop
  have c1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((X / (q.1.1 - X) : ℝ) : ℂ) := by fun_prop
  have d1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.1.1⁻¹ / (4 * X) : ℝ) : ℂ) := by fun_prop
  have dT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 * (1 - q.2.1) * (2 * X * qm) := by fun_prop
  have hu : Measurable fun q : LF.Momentum × (ℝ × ℝ) => (q.1.1 - X) * q.2.1 * q.1.1⁻¹ := by fun_prop
  have hy : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 := by fun_prop
  have hτ : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 := by fun_prop
  obtain ⟨b1, b0, -⟩ := meas_brackets (meas_kap X qm) hu hy hτ (2 * X * qm)
  exact ⟨mv.mul (a1.mul ((pw _ hu).mul (n0.mul (pw _ b0)))),
    mv.mul (a1.mul ((pw _ hu).mul ((pw _ hτ).mul ((n1.mul (pw _ b1)).sub (n0.mul (pw _ b0)))))),
    mv.mul (c1.mul (a1.mul (n4.mul (pw _ dH)))),
    mv.mul ((a1.mul ((t2.mul m2).mul (pw _ dL))).add (c1.mul ((a1.mul ((t2.mul m5).mul (pw _ dH))).sub ((d1.mul m6).mul (pw _ dT)))))⟩

/-- **[P5.V.1.X6.h51]** The four families are entire in `ε`. -/
theorem differentiable_fams (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) (m : LF.Momentum) {y τ : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (Differentiable ℂ fun ε => famJ G A B Pp Pm X qm ε m y) ∧ (Differentiable ℂ fun ε => famR G A B Pp Pm X qm ε m y τ) ∧
      (Differentiable ℂ fun ε => famH G A B Pp Pm X qm ε m y τ) ∧ Differentiable ℂ fun ε => famU G A B Pp Pm X qm ε m y τ := by
  rcases vDens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
  swap
  · unfold famJ famR famH famU
    simp only [hd, zero_mul]
    exact ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _⟩
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  obtain ⟨b1, -, -⟩ := h.BL hy (τ := τ) ⟨hτ.1.le, hτ.2⟩
  obtain ⟨d1, -, -⟩ := h.BL hy (τ := 0) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hp, -, -, -, -, -, ha, -, -, -⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have hu : 0 < (m.1 - X) * y * m.1⁻¹ := by positivity
  have p1 : ∀ {Δ : ℝ}, 0 < Δ → Differentiable ℂ fun ε : ℂ => (Δ : ℂ) ^ (-1 - ε) := fun {Δ} hΔ =>
    ((differentiable_const _).sub differentiable_id).const_cpow (Or.inl (ofReal_ne_zero.2 hΔ.ne'))
  have p0 : ∀ {Δ : ℝ}, 0 < Δ → Differentiable ℂ fun ε : ℂ => (Δ : ℂ) ^ (-ε) := fun {Δ} hΔ =>
    differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.2 hΔ.ne'))
  have hBτ := lt_of_lt_of_le (show 0 < 2 * X ^ 2 * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X))) by positivity) b1
  have hB0 := lt_of_lt_of_le (show 0 < 2 * X ^ 2 * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X))) by positivity) d1
  have nL : ∀ t : ℂ, Differentiable ℂ fun ε => virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y t := fun t =>
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 t).1
  have nL2 : Differentiable ℂ fun ε => virtNL2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 0).2.1
  have nH : ∀ t : ℂ, Differentiable ℂ fun ε => virtNH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y t := fun t =>
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 t).1
  have nH2 : Differentiable ℂ fun ε => virtNH2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 0).2.1
  have nW : Differentiable ℂ fun ε => virtWH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1
  exact ⟨(((p1 hu).mul ((nL _).mul (p1 hB0))).const_mul _).const_mul _,
    (((p1 hu).mul ((p1 hτ.1).mul (((nL _).mul (p1 hBτ)).sub ((nL _).mul (p1 hB0))))).const_mul _).const_mul _,
    ((((nH _).mul (p1 bH.1)).const_mul _).const_mul _).const_mul _,
    ((((nL2.const_mul _).mul (p0 bL.1)).const_mul _).add ((((((nH2.const_mul _).mul (p0 bH.1)).const_mul _).sub
      ((nW.const_mul _).mul (p0 bT.1))).const_mul _))).const_mul _⟩

/-- **[P5.V.1.X6.d40]** The measure over `(k⁺, k_T)` and `y`. -/
noncomputable def virtMu2 : Measure (LF.Momentum × ℝ) := volume.prod (volume.restrict (Ioo (0 : ℝ) 1))

instance : SFinite virtMu2 := by unfold virtMu2; infer_instance

/-- **[P5.V.1.X6.7b] The four families are dominated holomorphic families** on `|ε| < 1/8`. -/
theorem dominated_fams (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    (∃ b, DR.DominatedHolo virtMu2 (fun ε q => famJ G A B Pp Pm X qm ε q.1 q.2) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo virtMu3 (fun ε q => famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) b (1 / 8)) ∧
    (∃ b, DR.DominatedHolo virtMu3 (fun ε q => famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) b (1 / 8)) ∧
    ∃ b, DR.DominatedHolo virtMu3 (fun ε q => famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) b (1 / 8) := by
  obtain ⟨CJ, -, hJ⟩ := famJ_bound hG hL hX hq A B Pp Pm
  obtain ⟨CR, hR⟩ := famR_bound hG hL hX hq A B Pp Pm
  obtain ⟨CH, hH⟩ := famH_bound hG hL hX hq A B Pp Pm
  obtain ⟨CU, hU⟩ := famU_bound hG hL hX hq A B Pp Pm
  obtain ⟨hw, hae⟩ := virtWt_facts (X := X) (qm := qm) (β := 15 / 16) hq (by norm_num)
  have hae2 : ∀ᵐ q ∂virtMu2, q.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure LF.Momentum))).ae (ae_restrict_mem measurableSet_Ioo)
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb : ∀ {ε : ℂ}, ε ∈ Metric.ball (0 : ℂ) (1 / 8) → ‖ε‖ ≤ 1 / 8 := fun h => (mem_ball_zero_iff.1 h).le
  refine ⟨⟨fun q => CJ * (outDom X qm (13 / 8) q.1 * virtOm (15 / 16) q.2), by norm_num, ?_, fun ε _ => ?_,
      hae2.mono fun q h => (differentiable_fams hG hX hq A B Pp Pm q.1 h hh).1.differentiableOn, hae2.mono fun q h ε hε => hJ ε (hb hε) q.1 q.2 h⟩,
    ⟨fun q => CR * virtWt X qm (15 / 16) q, by norm_num, hw.const_mul _, fun ε _ => (measurable_fams hG A B Pp Pm X qm ε).2.1.aestronglyMeasurable,
      hae.mono fun q h => (differentiable_fams hG hX hq A B Pp Pm q.1 h.1 h.2).2.1.differentiableOn, hae.mono fun q h ε hε => hR ε (hb hε) q h.1 h.2⟩,
    ⟨fun q => CH * virtWt X qm (15 / 16) q, by norm_num, hw.const_mul _, fun ε _ => (measurable_fams hG A B Pp Pm X qm ε).2.2.1.aestronglyMeasurable,
      hae.mono fun q h => (differentiable_fams hG hX hq A B Pp Pm q.1 h.1 h.2).2.2.1.differentiableOn, hae.mono fun q h ε hε => hH ε (hb hε) q h.1 h.2⟩,
    ⟨fun q => CU * virtWt X qm (15 / 16) q, by norm_num, hw.const_mul _, fun ε _ => (measurable_fams hG A B Pp Pm X qm ε).2.2.2.aestronglyMeasurable,
      hae.mono fun q h => (differentiable_fams hG hX hq A B Pp Pm q.1 h.1 h.2).2.2.2.differentiableOn, hae.mono fun q h ε hε => hU ε (hb hε) q h.1 h.2⟩⟩
  · exact ((integrable_outDom hq (by norm_num)).mul_prod (integrable_virtOm (by norm_num))).const_mul _
  · have h := (measurable_fams hG A B Pp Pm X qm ε).1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const) : Measurable fun q : LF.Momentum × ℝ => (q.1, (q.2, (0 : ℝ))))
    exact h.aestronglyMeasurable

/-- **[P5.V.1.X6.h52]** The `τ` integral of the jet pole. -/
theorem integral_jet {ε : ℂ} (hre : ε.re < 0) :
    IntegrableOn (fun τ : ℝ => (τ : ℂ) ^ (-1 - ε)) (Ioo 0 1) ∧ ∫ τ in Ioo (0 : ℝ) 1, (τ : ℂ) ^ (-1 - ε) = -(1 / ε) := by
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have hr : -1 < (-1 - ε).re := by simp; linarith
  constructor
  · exact (((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hr).1)).mono_set Ioo_subset_Ioc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr)]
    rw [show -1 - ε + 1 = -ε by ring]
    simp [zero_cpow (neg_ne_zero.2 h0)]

/-- **[P5.V.1.X6.h53]** A function of `(k, y)` times a power of `τ`, integrated over [P5.V.1.X6.d29]. -/
theorem integral_jet_mul {g : LF.Momentum × ℝ → ℂ} (hg : Integrable g virtMu2) {ε : ℂ} (hre : ε.re < 0) :
    Integrable (fun q : LF.Momentum × (ℝ × ℝ) => g (q.1, q.2.1) * (q.2.2 : ℂ) ^ (-1 - ε)) virtMu3 ∧
      ∫ q : LF.Momentum × (ℝ × ℝ), g (q.1, q.2.1) * (q.2.2 : ℂ) ^ (-1 - ε) ∂virtMu3 = -(1 / ε) * ∫ q, g q ∂virtMu2 := by
  obtain ⟨jt, je⟩ := integral_jet hre
  have mp : MeasurePreserving MeasurableEquiv.prodAssoc (virtMu2.prod (volume.restrict (Ioo (0 : ℝ) 1))) virtMu3 :=
    measurePreserving_prodAssoc _ _ _
  constructor
  · exact (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1 (hg.mul_prod jt)
  · rw [← mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding, ← je, mul_comm]
    exact integral_prod_mul g fun τ : ℝ => (τ : ℂ) ^ (-1 - ε)

/-- **[P5.V.1.X6.h54]** Linearity for the split [P5.V.1.X6.7a]. -/
theorem integral_split {α : Type*} [MeasurableSpace α] {μ : Measure α} {F r j h u : α → ℂ} {c d J : ℂ}
    (e : ∀ᵐ q ∂μ, F q = c * (r q + j q + h q) + d * u q) (ir : Integrable r μ) (ij : Integrable j μ) (ih : Integrable h μ)
    (iu : Integrable u μ) (hj : ∫ q, j q ∂μ = J) :
    ∫ q, F q ∂μ = c * (J + (∫ q, r q ∂μ) + ∫ q, h q ∂μ) + d * ∫ q, u q ∂μ := by
  have i1 : Integrable (fun q => r q + j q) μ := ir.add ij
  have i2 : Integrable (fun q => r q + j q + h q) μ := i1.add ih
  rw [integral_congr_ae e, integral_add (i2.const_mul c) (iu.const_mul d), integral_const_mul, integral_const_mul, integral_add i1 ih,
    integral_add ir ij, hj]
  ring

/-- **[P5.V.1.X6.d41] The value of the exact virtual cut** without prefactor, for one photon mode: explicit poles times the
integrals of the four families. -/
noncomputable def virtPol (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) : ℂ :=
  Gamma (1 + ε) * (-(1 / ε) * (∫ q, famJ G A B Pp Pm X qm ε q.1 q.2 ∂virtMu2) + (∫ q, famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) +
    ∫ q, famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) + Gamma ε * ∫ q, famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3

/-- **[P5.V.1.X6.7] The poles of the exact virtual cut.** For `|ε| < 1/8`, `Re ε < 0` the integral at `η = 0` is
`Γ(1+ε) (-(1/ε) ∫ famJ + ∫ famR + ∫ famH) + Γ(ε) ∫ famU`. All four integrals are analytic at `0` by [P5.V.1.X6.7b]. -/
theorem integral_virtFam (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ}
    (hε : ‖ε‖ < 1 / 8) (hre : ε.re < 0) :
    ∫ q, virtFam G A B Pp Pm X qm ε 0 q.1 q.2.1 q.2.2 ∂virtMu3 = virtPol G A B Pp Pm X qm ε := by
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  obtain ⟨⟨bJ, dJ⟩, ⟨bR, dR⟩, ⟨bH, dH⟩, ⟨bU, dU⟩⟩ := dominated_fams hG hL hX hq A B Pp Pm
  have hb : ε ∈ Metric.ball (0 : ℂ) (1 / 8) := mem_ball_zero_iff.2 hε
  obtain ⟨iJ, eJ⟩ := integral_jet_mul (dJ.integrable hb) hre
  exact integral_split ((virtWt_facts (X := X) (qm := qm) (β := 15 / 16) hq (by norm_num)).2.mono fun q h =>
    virtFam_split hG hX hq A B Pp Pm h0 q.1 h.1 h.2) (dR.integrable hb) iJ (dH.integrable hb) (dU.integrable hb) eJ

/-- **[P5.V.1.X6.h55]** The value [P5.V.1.X6.d41] is meromorphic at `0`. -/
theorem meromorphicAt_virtPol (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    MeromorphicAt (virtPol G A B Pp Pm X qm) 0 := by
  obtain ⟨⟨bJ, dJ⟩, ⟨bR, dR⟩, ⟨bH, dH⟩, ⟨bU, dU⟩⟩ := dominated_fams hG hL hX hq A B Pp Pm
  have g1 : MeromorphicAt (fun ε : ℂ => Gamma (1 + ε)) 0 :=
    (DR.analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero_of_re_pos (by simp))).meromorphicAt
  have i1 : MeromorphicAt (fun ε : ℂ => 1 / ε) 0 := (MeromorphicAt.const _ _).div analyticAt_id.meromorphicAt
  have g0 : MeromorphicAt (fun ε : ℂ => Gamma ε) 0 := (g1.mul i1).congr (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : ε ≠ 0 := hε
    simp only [Pi.mul_apply]
    rw [add_comm, Gamma_add_one _ hε]; field_simp)
  exact (g1.mul (((i1.neg.mul dJ.analyticAt.meromorphicAt).add dR.analyticAt.meromorphicAt).add dH.analyticAt.meromorphicAt)).add
    (g0.mul dU.analyticAt.meromorphicAt)

end DISFact.NonVac
