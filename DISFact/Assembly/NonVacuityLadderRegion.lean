import DISFact.Assembly.NonVacuityStruckRegion
import DISFact.Assembly.NonVacuityPdfPole
import DISFact.Assembly.NonVacuityPdfLadder
import DISFact.Assembly.NonVacuityPdfCancel

/-!
# [P5.V.1.L3] The two region terms of the ladder for the witness, near `ε = 0`

`ladder_region_value`: the region term `T_{T}` of the ladder cut, as two integrals over the plus momentum `p` of the quark.
It has the collinear pole `Γ(-ε)`. `ladder_top_value`: the region term `T_{T,x,y}` (gluon in the PDF) with the UV pole `Γ(ε)`.
The constant [P5.V.1.L3.d3] is the same.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.RegionLim _root_.DISFact.PartonicEval NonVacuityPdf

/-! ### Two meromorphic functions -/

/-- **[P5.V.1.L3.h1]** Two meromorphic functions that agree for `Re ε < 0` near `0` agree near `0`. -/
theorem eventuallyEq_of_re_neg {W G : ℂ → ℂ} (hW : MeromorphicAt W 0) (hG : MeromorphicAt G 0)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), W ε = G ε) : W =ᶠ[𝓝[≠] 0] G := by
  rcases (hW.sub hG).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact h0.mono fun ε h => sub_eq_zero.1 h
  · have := DR.neBot_nhdsWithin_re_neg
    obtain ⟨ε, h1, h2⟩ := (h.and (h0.filter_mono DR.nhdsWithin_re_neg_le)).exists
    exact absurd (sub_eq_zero.2 h1) h2

/-! ### The integrals over the plus momentum -/

/-- **[P5.V.1.L3.d1]** The integral of the region term, metric photon mode: `(1-p)²/p (1 - x/p) ŝ^{-ε}`, with
`ŝ = Q² (p - x)/x`. -/
noncomputable def ladA (x Q : ℝ) (ε : ℂ) : ℂ :=
  ∫ p in Ioo x 1, (((1 - p) ^ 2 / p * (1 - x / p) : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.L3.d2]** The same for the momentum photon mode: `x/p` in place of `1 - x/p`. -/
noncomputable def ladB (x Q : ℝ) (ε : ℂ) : ℂ :=
  ∫ p in Ioo x 1, (((1 - p) ^ 2 / p * (x / p) : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.L3.d3]** The common constant of the two region terms. -/
noncomputable def ladN (e : ℝ) (ε : ℂ) : ℂ := wL⁻¹ * (e : ℂ) ^ 2 * wN ε

/-- **[P5.V.1.L3.d4]** Coefficient of the momentum photon mode in the region term. -/
noncomputable def regCoefB (i : StructFn) (x : ℝ) (ε : ℂ) : ℂ :=
  match i with
  | .F1 => 1 / 2
  | .F2 => x * (3 - 2 * ε)

/-- **[P5.V.1.L3.h2] The variable `p = x/z`.** -/
theorem integral_inv_sub {x : ℝ} (hx : 0 < x) (g : ℝ → ℂ) :
    ∫ z in Ioo x 1, (z : ℂ)⁻¹ * g (x / z) = ∫ p in Ioo x 1, (p : ℂ)⁻¹ * g p := by
  have him : (fun z : ℝ => x / z) '' Ioo x 1 = Ioo x 1 := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 := hx.trans hz.1
      exact ⟨by rw [lt_div_iff₀ hz0]; nlinarith [hz.2], by change x / z < 1; rw [div_lt_one hz0]; exact hz.1⟩
    · intro hp
      have hp0 := hx.trans hp.1
      refine ⟨x / p, ⟨by rw [lt_div_iff₀ hp0]; nlinarith [hp.2], by rw [div_lt_one hp0]; exact hp.1⟩, ?_⟩
      change x / (x / p) = p
      field_simp
  have hd : ∀ z ∈ Ioo x 1, HasDerivWithinAt (fun z : ℝ => x / z) (-(x / z ^ 2)) (Ioo x 1) z := fun z hz => by
    have h0 : z ≠ 0 := (hx.trans hz.1).ne'
    have h := ((hasDerivAt_inv h0).const_mul x).hasDerivWithinAt (s := Ioo x 1)
    refine (h.congr_deriv ?_).congr (fun y _ => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
    field_simp
  have hinj : InjOn (fun z : ℝ => x / z) (Ioo x 1) := fun a ha b hb hab => by
    have ha0 := (hx.trans ha.1).ne'
    have hb0 := (hx.trans hb.1).ne'
    have h : x / a = x / b := hab
    field_simp at h
    exact h.symm
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj fun p => (p : ℂ)⁻¹ * g p
  rw [him] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hz0 := hx.trans hz.1
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [abs_neg, abs_of_pos (div_pos hx (pow_pos hz0 2)), real_smul]
  push_cast
  field_simp

/-- **[P5.V.1.L3.h3]** The integrals over `p` are analytic at `ε = 0`. -/
theorem analyticAt_ladInt {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {w : ℝ → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ p ∈ Ioo x 1, |w p| ≤ C) :
    ∃ B : ℝ → ℝ, DR.DominatedHolo (volume.restrict (Ioo x 1))
      (fun ε p => ((w p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) B (1 / 2) := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ((x + 1) / 2) ⟨by linarith, by linarith⟩)
  set M : ℝ := Q ^ 2 / x with hM
  have hM0 : 0 < M := by positivity
  refine ⟨fun p => C * (1 + M + M ^ (-(1 / 2) : ℝ) * (p - x) ^ (-(1 / 2) : ℝ)), by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : IntegrableOn (fun p : ℝ => (p - x) ^ (-(1 / 2) : ℝ)) (Ioo x 1) := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x) (r := -(1 / 2)) (by norm_num)).comp_sub_right x
      rw [zero_add, sub_add_cancel, intervalIntegrable_iff_integrableOn_Ioo_of_le hx1.le] at h
      exact h
    exact ((integrableOn_const (by simp)).add (h1.const_mul _)).const_mul _
  · intro ε _
    have : Measurable fun p : ℝ => ((w p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) := by fun_prop
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun p hp => ?_)
    have hs : 0 < Q ^ 2 * (p - x) / x := div_pos (mul_pos hQ2 (sub_pos.2 hp.1)) hx
    have hsC : ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    exact ((differentiable_id.neg.const_cpow (.inl hsC)).const_mul _).differentiableOn
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun p hp ε hε => ?_)
    have hs : 0 < Q ^ 2 * (p - x) / x := div_pos (mul_pos hQ2 (sub_pos.2 hp.1)) hx
    have hpx : 0 < p - x := sub_pos.2 hp.1
    have hre : |ε.re| ≤ 1 / 2 := (abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hs, neg_re]
    refine mul_le_mul (hC p hp) ?_ (by positivity) hC0
    have hsM : Q ^ 2 * (p - x) / x = M * (p - x) := by rw [hM]; ring
    have hle : Q ^ 2 * (p - x) / x ≤ M := by rw [hsM]; nlinarith [hp.2]
    rw [← Real.mul_rpow hM0.le hpx.le, ← hsM]
    have hr := Real.rpow_nonneg hs.le (-(1 / 2))
    rcases le_total 1 (Q ^ 2 * (p - x) / x) with h1 | h1
    · have : (Q ^ 2 * (p - x) / x) ^ (-ε.re) ≤ (Q ^ 2 * (p - x) / x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [abs_le.1 hre])
      rw [Real.rpow_one] at this
      linarith
    · have : (Q ^ 2 * (p - x) / x) ^ (-ε.re) ≤ (Q ^ 2 * (p - x) / x) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs h1 (by linarith [abs_le.1 hre])
      linarith

/-- **[P5.V.1.L3.h4]** Bounds of the two weights. -/
theorem abs_ladWeight_le {x : ℝ} (hx : 0 < x) {p : ℝ} (hp : p ∈ Ioo x 1) :
    |(1 - p) ^ 2 / p * (1 - x / p)| ≤ x⁻¹ ∧ |(1 - p) ^ 2 / p * (x / p)| ≤ x⁻¹ := by
  have hp0 := hx.trans hp.1
  have h1 : 0 ≤ x / p := by positivity
  have h2 : x / p ≤ 1 := (div_le_one hp0).2 hp.1.le
  have h3 : 0 ≤ (1 - p) ^ 2 / p := by positivity
  have h4 : (1 - p) ^ 2 / p ≤ x⁻¹ := by
    rw [div_eq_mul_inv]
    have h5 : p⁻¹ ≤ x⁻¹ := inv_anti₀ hx hp.1.le
    have h6 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.2]
    have h7 : 0 ≤ p⁻¹ := by positivity
    nlinarith
  constructor
  · rw [abs_of_nonneg (mul_nonneg h3 (by linarith))]; nlinarith
  · rw [abs_of_nonneg (mul_nonneg h3 h1)]; nlinarith

/-- **[P5.V.1.L3.h5]** `ladA` and `ladB` are analytic at `0`. -/
theorem analyticAt_ladAB {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    AnalyticAt ℂ (ladA x Q) 0 ∧ AnalyticAt ℂ (ladB x Q) 0 := by
  obtain ⟨_, h1⟩ := analyticAt_ladInt hx hx1 hQ (w := fun p => (1 - p) ^ 2 / p * (1 - x / p)) (by fun_prop)
    fun p hp => (abs_ladWeight_le hx hp).1
  obtain ⟨_, h2⟩ := analyticAt_ladInt hx hx1 hQ (w := fun p => (1 - p) ^ 2 / p * (x / p)) (by fun_prop)
    fun p hp => (abs_ladWeight_le hx hp).2
  exact ⟨h1.analyticAt, h2.analyticAt⟩

/-- **[P5.V.1.L3.h5b]** The integrands are integrable for `Re ε < 0`. -/
theorem integrable_ladAB {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) :
    IntegrableOn (fun p : ℝ => (((1 - p) ^ 2 / p * (1 - x / p) : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) ∧
    IntegrableOn (fun p : ℝ => (((1 - p) ^ 2 / p * (x / p) : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) := by
  have hM : 0 < Q ^ 2 / x := by positivity
  have key : ∀ w : ℝ → ℝ, Measurable w → (∀ p ∈ Ioo x 1, |w p| ≤ x⁻¹) →
      IntegrableOn (fun p : ℝ => ((w p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) := by
    intro w hw hb
    refine Integrable.mono' (g := fun _ => x⁻¹ * (Q ^ 2 / x) ^ (-ε.re)) (integrableOn_const (by simp))
      (by have : Measurable fun p : ℝ => ((w p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) := by fun_prop
          exact this.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun p hp => ?_))
    have hs : 0 < Q ^ 2 * (p - x) / x := div_pos (mul_pos (by positivity) (sub_pos.2 hp.1)) hx
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hs, neg_re]
    refine mul_le_mul (hb p hp) (Real.rpow_le_rpow hs.le ?_ (by linarith)) (by positivity) (by positivity)
    rw [show Q ^ 2 * (p - x) / x = Q ^ 2 / x * (p - x) by ring]
    nlinarith [hp.2]
  exact ⟨key _ (by fun_prop) fun p hp => (abs_ladWeight_le hx hp).1, key _ (by fun_prop) fun p hp => (abs_ladWeight_le hx hp).2⟩

/-! ### The region term `T_{T}` -/

/-- **[P5.V.1.L3.h6]** The tree PDF of the witness is `(1 - p)²` times the constant [P5.V.1.P4.d2]. -/
theorem edge_treePdf (nf : ℕ) (f : Fin nf) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    collinsTreePdf (edgeQuarkTarget nf f) ((edgeQuarkTarget nf f).treeQuarkDensity f) p =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (((1 - p) ^ 2 : ℝ) * wF) := by
  have hi : Integrable (fun k : ℝ × EuclideanSpace ℝ (Fin 2) => (NonVacuityPdf.wG k : ℂ)) (volume.prod volume) := by
    have := (dominated_wP_one one_pos le_rfl).integrable (Metric.mem_ball_self one_pos)
    exact this.congr (.of_forall fun k => wP_zero 1 1 k)
  unfold collinsTreePdf
  congr 1
  rw [wF, show (∫ k : LF.Momentum, (NonVacuityPdf.wG k : ℂ)) = ∫ v : EuclideanSpace ℝ (Fin 2), ∫ u : ℝ, (NonVacuityPdf.wG (u, v) : ℂ) from
    integral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) _ hi,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h := edgeDens_eq nf f p u v
  unfold edgeDens at h
  have hP : p * (edgeQuarkTarget nf f).Pplus = p := mul_one p
  simp only [hP]
  rw [h, ite_eq_left ⟨hp.1, hp.2.le⟩, edgeProf, NonVacuityPdf.wG, show -2 * (|u| + ‖v‖ ^ 2) = -2 * ‖v‖ ^ 2 + -2 * |u| by ring, Real.exp_add]
  push_cast
  ring

/-- **[P5.V.1.L3.d5]** The region term `T_{T}` without the coupling factor. The first part has the collinear pole. -/
noncomputable def ladT (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * wF * (regCoef i x * ((1 - ε) * (Gamma (-ε) / Gamma (1 - 2 * ε)) * ladA x Q ε) +
    regCoefB i x ε * (Gamma (1 - ε) / Gamma (2 - 2 * ε) * ladB x Q ε))

/-- **[P5.V.1.L3.h5c]** `Γ(ε)` and `Γ(-ε)` are meromorphic at `0`; the other factors are analytic there. -/
theorem gamma_mero : MeromorphicAt (fun ε : ℂ => Gamma ε) 0 ∧ MeromorphicAt (fun ε : ℂ => Gamma (-ε)) 0 ∧
    AnalyticAt ℂ (fun ε : ℂ => (Gamma (1 - 2 * ε))⁻¹) 0 ∧ AnalyticAt ℂ (fun ε : ℂ => (Gamma (2 - 2 * ε))⁻¹) 0 ∧
    AnalyticAt ℂ (fun ε : ℂ => Gamma (1 - ε)) 0 := by
  have hinv : ∀ c d : ℂ, AnalyticAt ℂ (fun ε : ℂ => (Gamma (c + d * ε))⁻¹) 0 := fun c d => by
    have h : Differentiable ℂ fun ε : ℂ => (Gamma (c + d * ε))⁻¹ :=
      differentiable_one_div_Gamma.comp ((differentiable_id.const_mul d).const_add c)
    exact h.analyticAt 0
  have h1 := (hinv 0 1).meromorphicAt.inv
  have h2 := (hinv 0 (-1)).meromorphicAt.inv
  have h3 := hinv 1 (-2)
  have h4 := hinv 2 (-2)
  have h5 := (hinv 1 (-1)).inv (by simp)
  simp only [Pi.inv_def, inv_inv, zero_add, one_mul, neg_mul] at h1 h2
  simp only [Pi.inv_def, inv_inv, one_mul, neg_mul, ← sub_eq_add_neg] at h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **[P5.V.1.L3.h5d]** The normalization is analytic at `0`. -/
theorem analyticAt_wN : AnalyticAt ℂ wN 0 := by
  have h2p : (2 * Real.pi : ℂ) ∈ slitPlane := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]; exact ofReal_mem_slitPlane.2 (by positivity)
  have hπ : (Real.pi : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 Real.pi_pos
  unfold wN loopNorm
  exact ((analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) h2p)).mul analyticAt_const).mul
    (analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hπ)

/-- **[P5.V.1.L3.h5e]** The region term `T_{T}` is meromorphic at `0`. -/
theorem meromorphicAt_ladT (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    MeromorphicAt (ladT e i x Q) 0 := by
  obtain ⟨-, g1, g2, g3, g4⟩ := gamma_mero
  obtain ⟨a1, a2⟩ := analyticAt_ladAB hx hx1 hQ
  have hN : AnalyticAt ℂ (ladN e) 0 := analyticAt_const.mul analyticAt_wN
  have hB : AnalyticAt ℂ (regCoefB i x) 0 := by
    cases i
    · exact analyticAt_const
    · exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have h1 : AnalyticAt ℂ (fun ε : ℂ => 1 - ε) 0 := analyticAt_const.sub analyticAt_id
  exact (hN.mul analyticAt_const).meromorphicAt.mul (((MeromorphicAt.const _ 0).mul ((h1.meromorphicAt.mul
    (g1.mul g2.meromorphicAt)).mul a1.meromorphicAt)).add (hB.meromorphicAt.mul ((g4.mul g3).mul a2).meromorphicAt))

/-- **[P5.V.1.L3.h5f]** The PDF ladder is meromorphic at `0`. -/
theorem meromorphicAt_ladG {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    MeromorphicAt (fun ε => wN ε * (1 - ε) * Gamma ε * ∫ y, ladF x ε y) 0 :=
  ((analyticAt_wN.mul (analyticAt_const.sub analyticAt_id)).meromorphicAt.mul gamma_mero.1).mul
    (dominated_ladF hx hx1).analyticAt.meromorphicAt

/-- **[P5.V.1.L3.h7]** The photon weights of the kernel over `StructFn.weight z`. -/
theorem photon_weights (i : StructFn) {Q z x : ℝ} (hQ : 0 < Q) (hz : 0 < z) {ε : ℂ} (hne : (1 - ε : ℂ) ≠ 0) :
    (i.weight x : ℂ) * (photonA i z ε / (i.weight z : ℂ)) * (2 * (1 - ε)) = 2 * regCoef i x ∧
    (i.weight x : ℂ) * (photonB i Q z ε / (i.weight z : ℂ)) * (4 * (1 - ε) * Q ^ 2 / z) = 16 * regCoefB i x ε * z := by
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h2 : (2 - 2 * ε : ℂ) ≠ 0 := by rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  cases i <;> constructor <;> simp only [photonA, photonB, StructFn.weight, regCoef, regCoefB, ofReal_one] <;>
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring] <;> field_simp <;> ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L3.a] The region term `T_{T}` of the ladder cut for the witness near `ε = 0`**, on every labelling. -/
theorem ladder_region_value (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin (ladderG f).g.nV))
    (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ren.ct (edgeQuarkTarget th.nf f) i x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0]
      fun ε => FR.couplingFactor μ ε 2 * ladT (th.charge f) i x Q ε := by
  set T := edgeQuarkTarget th.nf f with hTd
  have hT : T.CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨α, hα, hα1, Hf⟩ := exists_treePdf_holderAt' T hT
  obtain ⟨⟨F0, L0, hH⟩, -⟩ := Hf f x ⟨hx, hx1⟩
  set f0 := collinsTreePdf T (T.treeQuarkDensity f) with hf0
  have hfam := (polyFamily_real_all i th ren.ct f hQ hμ).1
  set Ker : ℂ → CoeffFn := fun ε => disOneLoop th radialDimReg ren.ct (.quark f) (ladderG f) i Q μ ε with hKer
  have hfam' : PolyFamily Ker α := ⟨fun ε h0 h1 => hfam.poly ε h0 (h1.trans_le hα1),
    fun ε h0 h1 => hfam.delta ε h0 (h1.trans_le hα1), fun ε h0 h1 => hfam.reg ε h0 (h1.trans_le hα1),
    fun z hz ε h0 h1 => hfam.holo z hz ε h0 (h1.trans_le hα1), hfam.mero⟩
  obtain ⟨hmer, -⟩ := hH.conv_analytic hfam' hα le_rfl
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hcA : AnalyticAt ℂ (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  have hG : MeromorphicAt (ladT (th.charge f) i x Q) 0 := meromorphicAt_ladT _ i hx hx1 hQ
  refine EventuallyEq.trans ?_ (eventuallyEq_of_re_neg (W := fun ε => (i.weight x : ℂ) * conv (Ker ε) f0 x)
    ((MeromorphicAt.const _ 0).fun_mul hmer) (hcA.meromorphicAt.fun_mul hG) ?_)
  · filter_upwards [evalD_ladder_relabel_all i ren ren.ct T hT hx hx1 hQ hμ μ f σV σH] with ε hε
    have hpdf0 : ren.pdfBare T 0 (.quark f) μ ε = f0 := funext fun ξ => (pdfBare_zero_eq_collins ren T f μ ξ ε).1
    rw [hε, hpdf0]
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hα), self_mem_nhdsWithin] with ε h1 h2
  have h2' : ε.re < 0 := h2
  have hεα : ‖ε‖ < α := mem_ball_zero_iff.1 h1
  have hε0 : ε ≠ 0 := by rintro rfl; simp at h2'
  have hε1 : ‖ε‖ < 1 := hεα.trans_le hα1
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  rw [(hH.conv_eq_integral hεα h2' (hfam'.poly ε hε0 hεα) (hfam'.delta ε hε0 hεα) (hfam'.reg ε hε0 hεα)).2,
    intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo]
  have g1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g2 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 - ε : ℂ) = (1 - ε) + 1 by ring, Gamma_add_one _ hne]
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  have g3 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * Gamma (2 - 2 * ε) := by
    rw [show (3 - 2 * ε : ℂ) = (2 - 2 * ε) + 1 by ring, Gamma_add_one _ h22]
  have g4 : Gamma (2 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  -- the integrand in terms of `p = x / z`
  set c : ℂ := realNorm (th.charge f) μ ε * (Real.pi : ℂ) ^ (1 - ε) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * 8 with hc
  set a : ℂ := regCoef i x * ((1 - ε) * (Gamma (-ε) / Gamma (1 - 2 * ε))) with ha
  set b : ℂ := regCoefB i x ε * (Gamma (1 - ε) / Gamma (2 - 2 * ε)) with hb
  have hint : ∀ z ∈ Ioo x 1, (i.weight x : ℂ) * ((Ker ε).plus z * (f0 (x / z) / z)) =
      c * ((z : ℂ)⁻¹ * (((1 - x / z) ^ 2 : ℝ) * ((Q ^ 2 * (x / z - x) / x : ℝ) : ℂ) ^ (-ε) *
        (a * ((1 - x / (x / z) : ℝ) : ℂ) + b * ((x / (x / z) : ℝ) : ℂ)))) := by
    intro z hz
    have hz0 := hx.trans hz.1
    have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
    have hf : f0 (x / z) = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (((1 - x / z) ^ 2 : ℝ) * wF) :=
      edge_treePdf th.nf f ⟨div_pos hx hz0, (div_lt_one hz0).2 hz.1⟩
    have hs : PartonicR.shat (Q ^ 2) z = Q ^ 2 * (x / z - x) / x := by
      change Q ^ 2 * (1 - z) / z = _
      field_simp
    have hxz : x / (x / z) = z := by field_simp
    obtain ⟨w1, w2⟩ := photon_weights i (x := x) hQ hz0 hne
    rw [disOneLoop_ladder_all th ren.ct f hQ hz0 hz.2 hε0 hε1 i, hf, yInt, hs, hxz, hc, ha, hb, g2, g3]
    have hwC := weight_ne_zero i hz0
    generalize ((Q ^ 2 * (x / z - x) / x : ℝ) : ℂ) ^ (-ε) = S
    generalize (((1 - x / z) ^ 2 : ℝ) : ℂ) = Y
    have e1 : (i.weight x : ℂ) * (photonA i z ε / (i.weight z : ℂ)) * (8 * (ε - 1) ^ 2 * (1 - z)) =
        8 * (1 - ε) * regCoef i x * (1 - z) := by linear_combination (4 * (1 - ε) * (1 - z)) * w1
    have e2 : (i.weight x : ℂ) * (photonB i Q z ε / (i.weight z : ℂ)) * (4 * (1 - ε) * Q ^ 2 / z) *
        (Gamma (1 - ε) / Gamma (2 - 2 * ε) - (1 - ε) * Gamma (1 - ε) / ((2 - 2 * ε) * Gamma (2 - 2 * ε))) =
        8 * regCoefB i x ε * z * (Gamma (1 - ε) / Gamma (2 - 2 * ε)) := by
      rw [w2, show (2 - 2 * ε : ℂ) * Gamma (2 - 2 * ε) = 2 * (1 - ε) * Gamma (2 - 2 * ε) by ring]
      field_simp
      ring
    have e3 : ∀ A B : ℂ, (i.weight x : ℂ) * (realNorm (th.charge f) μ ε * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * S *
        ((photonA i z ε * (8 * (ε - 1) ^ 2 * (1 - z)) + photonB i Q z ε * 0) * (Gamma (-ε) * Gamma (1 - ε) / A) +
          (photonA i z ε * 0 + photonB i Q z ε * (4 * (1 - ε) * Q ^ 2 / z)) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
          (photonA i z ε * 0 + photonB i Q z ε * (-(4 * (1 - ε) * Q ^ 2 / z))) * ((1 - ε) * Gamma (1 - ε) * Gamma (1 - ε) / B))) /
          (i.weight z : ℂ) * (((2 * Real.pi : ℂ) ^ 4)⁻¹ * (Y * wF) / z)) =
        realNorm (th.charge f) μ ε * (Real.pi : ℂ) ^ (1 - ε) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * (z : ℂ)⁻¹ * Y * S *
          (((i.weight x : ℂ) * (photonA i z ε / (i.weight z : ℂ)) * (8 * (ε - 1) ^ 2 * (1 - z))) * (Gamma (-ε) / A) +
            (i.weight x : ℂ) * (photonB i Q z ε / (i.weight z : ℂ)) * (4 * (1 - ε) * Q ^ 2 / z) *
              (Gamma (1 - ε) / Gamma (2 - 2 * ε) - (1 - ε) * Gamma (1 - ε) / B)) := by
      intro A B
      simp only [div_eq_mul_inv]
      have : Gamma (1 - ε) * (Gamma (1 - ε))⁻¹ = 1 := mul_inv_cancel₀ g1
      generalize Gamma (1 - ε) = G at *
      generalize G⁻¹ = G' at *
      linear_combination (realNorm (th.charge f) μ ε * (Real.pi : ℂ) ^ (1 - ε) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * (z : ℂ)⁻¹ * Y * S *
        (i.weight x : ℂ) * (i.weight z : ℂ)⁻¹ * ((photonA i z ε * (8 * (ε - 1) ^ 2 * (1 - z))) * (Gamma (-ε) * A⁻¹) +
          photonB i Q z ε * (4 * (1 - ε) * Q ^ 2 * (z : ℂ)⁻¹) * (G * (Gamma (2 - 2 * ε))⁻¹ - (1 - ε) * G * B⁻¹))) * this
    push_cast at e3 ⊢
    rw [e3, e1, e2]
    ring
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hint, integral_const_mul,
    integral_inv_sub hx fun p => ((1 - p) ^ 2 : ℝ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) *
        (a * ((1 - x / p : ℝ) : ℂ) + b * ((x / p : ℝ) : ℂ))]
  have hsplit : ∫ p in Ioo x 1, (p : ℂ)⁻¹ * (((1 - p) ^ 2 : ℝ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) *
      (a * ((1 - x / p : ℝ) : ℂ) + b * ((x / p : ℝ) : ℂ))) = a * ladA x Q ε + b * ladB x Q ε := by
    obtain ⟨i1, i2⟩ := integrable_ladAB hx hx1 hQ h2'
    unfold ladA ladB
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul a) (i2.const_mul b)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hsplit, hc, ha, hb]
  have h2p : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have hpow : hardMeasure ε = loopNorm ε * (2 * Real.pi : ℂ) ^ 4 := by
    unfold loopNorm hardMeasure
    rw [Complex.cpow_sub _ _ h2p, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have h3 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2p]; exact Complex.exp_ne_zero _
    field_simp
  have hp4 : (2 * Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 h2p
  unfold ladT ladN wN wL realNorm realPre
  rw [hpow]
  generalize ((2 * Real.pi : ℂ) ^ 4) = P4 at *
  have hP4 : P4 * P4⁻¹ = 1 := mul_inv_cancel₀ hp4
  simp only [one_div]
  linear_combination (FR.couplingFactor μ ε 2 * loopNorm ε * (2 * (Real.pi : ℂ) ^ 2) *
    (((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))⁻¹ * (2 / 3 * (4 * Real.pi) * (th.charge f : ℂ) ^ 2)) *
    (Real.pi : ℂ) ^ (1 - ε) * wF * 8 * (regCoef i x * ((1 - ε) * (Gamma (-ε) / Gamma (1 - 2 * ε))) * ladA x Q ε +
      regCoefB i x ε * (Gamma (1 - ε) / Gamma (2 - 2 * ε)) * ladB x Q ε)) * hP4

/-! ### The region term `T_{T,x,y}` -/

/-- **[P5.V.1.L3.h8]** A graph is one of its labellings. -/
theorem mem_labellings_refl {nf : ℕ} (Γ : CutGraph nf) : Γ ∈ labellings Γ := by
  classical
  exact Finset.mem_image.2 ⟨(Equiv.refl _, Equiv.refl _), Finset.mem_univ _, rfl⟩

/-- **[P5.V.1.L3.d6]** The region term `T_{T,x,y}` without the coupling factor, with the UV pole of the PDF. -/
noncomputable def ladU (e : ℝ) (i : StructFn) (x : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (regCoef i x * ((1 - ε) * Gamma ε * ∫ y, ladF x ε y))

attribute [local irreducible] CtGraphs.labellings

/-- **[P5.V.1.L3.h9]** The value of one labelling of the PDF ladder near `ε = 0`. -/
theorem pdfLadder_value {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) {x : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (fun ε => pdfGraphValue th radialDimReg ct (edgeQuarkTarget th.nf f) (ladderParton f false) (pdfLadder f false) x μ ε)
      =ᶠ[𝓝[≠] 0] fun ε => wL⁻¹ * (FR.couplingFactor μ ε 2 * (wN ε * (1 - ε) * Gamma ε * ∫ y, ladF x ε y)) := by
  filter_upwards [lad_class ct f hx hx1.le μ (meromorphicAt_ladG hx hx1) (Eventually.of_forall fun ε => rfl)] with ε h3
  have h4 := classSum_const ct (edgeQuarkTarget th.nf f) (ladderParton f false) (pdfLadder f false) x μ ε
    (pdfGraphValue th radialDimReg ct (edgeQuarkTarget th.nf f) (ladderParton f false) (pdfLadder f false) x μ ε)
    (fun Γ' h => pdfGraphValue_ladder_of_mem radialDimReg ct _ h x μ ε) (card_labellings_pdfLadder f false)
  have h5 : edgeClass ct f x μ ε .ladder = _ := h4
  rw [← h3, h5]
  exact (inv_mul_cancel_left₀ wL_ne _).symm

/-- **[P5.V.1.L3.h9a]** The Born factor of the region `{T, x, y}`. -/
theorem born_weight (i : StructFn) (x : ℝ) (e : ℂ) {A c w M : ℂ} {G I : ℂ} {ε : ℂ} (hA : A = w⁻¹ * (c * (M * (1 - ε) * G * I))) :
    (i.weight x : ℂ) * ((e ^ 2 * (if i = .F1 then 1 / 2 else 1)) * A) =
      c * (w⁻¹ * e ^ 2 * M * (regCoef i x * ((1 - ε) * G * I))) := by
  rw [hA]
  cases i <;> simp [StructFn.weight, regCoef] <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
set_option linter.constructorNameAsVariable false in
/-- **[P5.V.1.L3.b] The region term `T_{T,x,y}` of the ladder cut for the witness near `ε = 0`**, on every labelling. The
sum has one member. -/
theorem ladder_top_value (th : QCDTheory) (ct : CounterTerms th.nf) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ Γ ∈ labellings (OrderTwoShape.ladder.graph f f false),
      ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 3),
        evalD radialDimReg (regionTermExpr th ct (edgeQuarkTarget th.nf f) Γ i x Q μ R) ε =
      FR.couplingFactor μ ε 2 * ladU (th.charge f) i x ε := by
  obtain ⟨V₀, H₀⟩ := hasSkel_of_mem_labellings (mem_labellings_refl (OrderTwoShape.ladder.graph f f false))
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  have a1 := ladder_top_class ct hξ (edgeQuarkTarget th.nf f) hT f false H₀ i ⟨x, hx, hx1⟩ μ hQ.ne'
  have a2 := evalD_ladder_top_eq_pdfLadder ct hξ (edgeQuarkTarget th.nf f) hT f false H₀ i ⟨x, hx, hx1⟩ μ hQ.ne'
  filter_upwards [a1, a2, pdfLadder_value ct f μ hx hx1] with ε h1 h2 h3 Γ hΓ
  exact (h1 Γ hΓ).trans (h2.trans (born_weight i x (th.charge f) h3))

end DISFact.NonVac
