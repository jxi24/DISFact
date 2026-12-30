import DISFact.Assembly.NonVacuityVertexBound

/-!
# [P5.V.1.X9] First vertex order: the bound in `1/Q` from the two cuts at `ε ≠ 0`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo

set_option maxHeartbeats 1600000

/-! ### Families that are small at `ε ≠ 0` -/

/-- **[P5.V.1.X9.d9] Small at `ε ≠ 0`:** away from `ε = 0` the family grows at most like one power of `Q`, and on every line
`Re ε = -δ` near `0` it falls like one power `Q^{-p}`. The constants may depend on `δ`, the powers may not. -/
def EpsSmall (g : ℝ → ℂ → ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ M : ℝ, ∃ p > (0 : ℝ),
    (∀ δ > 0, ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖g Q ε‖ ≤ C * Q ^ M) ∧
    ∀ δ > 0, ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ ε : ℂ, ε.re = -δ → ‖ε‖ ≤ r → ‖g Q ε‖ ≤ C * Q ^ (-p)

/-- **[P5.V.1.X9.h3]** The difference of two such families. -/
theorem EpsSmall.sub {g h : ℝ → ℂ → ℂ} (hg : EpsSmall g) (hh : EpsSmall h) : EpsSmall fun Q ε => g Q ε - h Q ε := by
  obtain ⟨r, hr, M, p, hp, a1, a2⟩ := hg
  obtain ⟨s, hs, N, q, hq, b1, b2⟩ := hh
  have key : ∀ {a b c d Q C D : ℝ} {z w : ℂ}, 1 ≤ Q → a ≤ c → b ≤ c → ‖z‖ ≤ C * Q ^ a → ‖w‖ ≤ D * Q ^ b →
      ‖z - w‖ ≤ (|C| + |D|) * Q ^ c := fun {a b c d Q C D z w} hQ h1 h2 h3 h4 => by
    have h0 : 0 < Q := one_pos.trans_le hQ
    have e1 : C * Q ^ a ≤ |C| * Q ^ c := mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le hQ h1)
      (Real.rpow_nonneg h0.le _) (abs_nonneg C)
    have e2 : D * Q ^ b ≤ |D| * Q ^ c := mul_le_mul (le_abs_self D) (Real.rpow_le_rpow_of_exponent_le hQ h2)
      (Real.rpow_nonneg h0.le _) (abs_nonneg D)
    calc _ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ |C| * Q ^ c + |D| * Q ^ c := add_le_add (h3.trans e1) (h4.trans e2)
      _ = _ := by ring
  refine ⟨min r s, lt_min hr hs, max M N, min p q, lt_min hp hq, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, hC⟩ := a1 δ hδ
    obtain ⟨D, hD⟩ := b1 δ hδ
    refine ⟨|C| + |D|, ?_⟩
    filter_upwards [hC, hD, eventually_ge_atTop 1] with Q h1 h2 h3 ε h4 h5
    exact key (d := 0) h3 (le_max_left _ _) (le_max_right _ _) (h1 ε h4 (h5.trans (min_le_left _ _))) (h2 ε h4 (h5.trans (min_le_right _ _)))
  · obtain ⟨C, hC⟩ := a2 δ hδ
    obtain ⟨D, hD⟩ := b2 δ hδ
    refine ⟨|C| + |D|, ?_⟩
    filter_upwards [hC, hD, eventually_ge_atTop 1] with Q h1 h2 h3 ε h4 h5
    exact key (d := 0) h3 (neg_le_neg (min_le_left _ _)) (neg_le_neg (min_le_right _ _)) (h1 ε h4 (h5.trans (min_le_left _ _)))
      (h2 ε h4 (h5.trans (min_le_right _ _)))

/-- **[P5.V.1.X9.h4]** A factor that does not depend on `Q` and is continuous for `0 < |ε| ≤ 1/2`, for example a pole. -/
theorem EpsSmall.mul {g : ℝ → ℂ → ℂ} (hg : EpsSmall g) {c : ℂ → ℂ} (hc : ContinuousOn c (Metric.closedBall 0 (1 / 2) \ {0})) :
    EpsSmall fun Q ε => c ε * g Q ε := by
  obtain ⟨r, hr, M, p, hp, a1, a2⟩ := hg
  have hb : ∀ δ > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 2 → ‖c ε‖ ≤ B := fun δ hδ => by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2) ∩ {ε : ℂ | δ ≤ ‖ε‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono fun ε h => ⟨h.1, fun h0 => by
      have h1 : δ ≤ ‖ε‖ := h.2
      rw [mem_singleton_iff.1 h0, norm_zero] at h1
      linarith⟩)
    exact ⟨|B|, abs_nonneg _, fun ε h1 h2 => (hB ε ⟨mem_closedBall_zero_iff.2 h2, h1⟩).trans (le_abs_self B)⟩
  have key : ∀ {B C t : ℝ} {z w : ℂ}, 0 ≤ B → ‖z‖ ≤ B → ‖w‖ ≤ C * t → ‖z * w‖ ≤ B * C * t := fun h0 h1 h2 => by
    rw [norm_mul, mul_assoc]; exact mul_le_mul h1 h2 (norm_nonneg _) h0
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), M, p, hp, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, hC⟩ := a1 δ hδ
    obtain ⟨B, h0, hB⟩ := hb δ hδ
    refine ⟨B * C, hC.mono fun Q h1 ε h4 h5 => key h0 (hB ε h4 (h5.trans (min_le_right _ _))) (h1 ε h4 (h5.trans (min_le_left _ _)))⟩
  · obtain ⟨C, hC⟩ := a2 δ hδ
    obtain ⟨B, h0, hB⟩ := hb δ hδ
    refine ⟨B * C, hC.mono fun Q h1 ε h4 h5 => key h0 (hB ε ?_ (h5.trans (min_le_right _ _))) (h1 ε h4 (h5.trans (min_le_left _ _)))⟩
    have h6 := abs_re_le_norm ε
    rwa [h4, abs_neg, abs_of_pos hδ] at h6

/-- **[P5.V.1.X9.12]** Such a family is small at `ε = 0` too, if it is holomorphic there. -/
theorem EpsSmall.at_zero {f g : ℝ → ℂ → ℂ} (hg : EpsSmall g) {R : ℝ} (hR : 0 < R)
    (hf : ∀ᶠ Q in atTop, DifferentiableOn ℂ (f Q) (Metric.ball 0 R))
    (hfg : ∀ᶠ Q in atTop, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < R → f Q ε = g Q ε) :
    ∃ p > (0 : ℝ), (fun Q => f Q 0) =O[atTop] fun Q => Q ^ (-p) := by
  obtain ⟨r, hr, M, p, hp, a1, a2⟩ := hg
  have h1 : min r (R / 2) < R := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C, hC⟩ := zero_bound_of_lines (f := f) (M := M) (lt_min hr (half_pos hR)) h1 hp hf (fun δ hδ => by
    obtain ⟨C, hC⟩ := a1 δ hδ
    refine ⟨C, ?_⟩
    filter_upwards [hC, hfg] with Q h2 h3 ε h4 h5
    rw [h3 ε (norm_pos_iff.1 (hδ.trans_le h4)) (h5.trans_lt h1)]
    exact h2 ε h4 (h5.trans (min_le_left _ _))) (fun δ hδ => by
    obtain ⟨C, hC⟩ := a2 δ hδ
    refine ⟨C, ?_⟩
    filter_upwards [hC, hfg] with Q h2 h3 ε h4 h5
    have h0 : ε ≠ 0 := fun h => by rw [h, zero_re] at h4; linarith
    rw [h3 ε h0 (h5.trans_lt h1)]
    exact h2 ε h4 (h5.trans (min_le_left _ _)))
  refine ⟨p / 2, half_pos hp, IsBigO.of_bound C ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with Q h2 h3
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg h3 _)]

/-! ### Holomorphy on a ball that does not depend on `Q` -/

/-- **[P5.V.1.X9.h5]** The integral of a dominated holomorphic family is differentiable on the whole ball. -/
theorem dominated_differentiableAt {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : ℂ → X → ℂ} {B : X → ℝ} {r : ℝ}
    (h : DR.DominatedHolo ν F B r) {z : ℂ} (hz : ‖z‖ < r) : DifferentiableAt ℂ (fun ε => ∫ y, F ε y ∂ν) z := by
  have hs : Metric.ball z (r - ‖z‖) ⊆ Metric.ball 0 r := Metric.ball_subset_ball' (by rw [dist_zero_right]; linarith)
  exact DR.differentiableAt_integral_of_holo (sub_pos.2 hz) h.bound_integrable (fun w hw => h.meas w (hs hw))
    (h.holo.mono fun _ hy => hy.mono hs) (h.bound.mono fun _ hy w hw => hy w (hs hw))

/-- **[P5.V.1.X9.h6]** The photon weights are differentiable for `|ε| < 1`. -/
theorem vtxW_differentiableAt (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun ε => (vtxW nf f i x Q ε).1) z ∧ DifferentiableAt ℂ (fun ε => (vtxW nf f i x Q ε).2) z := by
  have h0 : (4 - 2 * z - 2 : ℂ) ≠ 0 := fun h => by
    have h1 : z = 1 := by linear_combination -h / 2
    rw [h1, norm_one] at hz; exact lt_irrefl _ hz
  have hd : DifferentiableAt ℂ (fun ε : ℂ => (4 - 2 * ε - 2)⁻¹) z := DifferentiableAt.fun_inv (by fun_prop) h0
  have k1 : ∀ a b : ℂ, DifferentiableAt ℂ (fun ε : ℂ => a / ((4 - 2 * ε - 2) * b)) z := fun a b =>
    (hd.const_mul (a / b)).congr_of_eventuallyEq (Eventually.of_forall fun ε => by
      beta_reduce
      rw [mul_comm (4 - 2 * ε - 2 : ℂ) b, ← div_div, div_eq_mul_inv (a / b)])
  have k0 : DifferentiableAt ℂ (fun ε : ℂ => 1 / (4 - 2 * ε - 2)) z := by simpa only [one_div] using hd
  have k2 : ∀ a b : ℂ, DifferentiableAt ℂ (fun ε : ℂ => a * (4 - 2 * ε - 1) / ((4 - 2 * ε - 2) * b)) z := fun a b =>
    (((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => a * (4 - 2 * ε - 1)) z)).mul (k1 1 b)).congr_of_eventuallyEq
      (Eventually.of_forall fun ε => by simp only [Pi.mul_apply]; rw [mul_one_div])
  unfold vtxW
  dsimp only
  rcases i with _ | _
  · exact ⟨k0, k1 1 _⟩
  · exact ⟨k1 _ _, k2 _ _⟩

/-! ### The region side as one function -/

/-- **[P5.V.1.X9.d10]** The coefficient of `1/ε` of the region terms with their part of the UV value. -/
noncomputable def vtxRegF (e : ℝ) (i : StructFn) (x μ Q : ℝ) (ε : ℂ) : ℂ :=
  FR.couplingFactor μ ε 2 * (ladN e ε * regCoef i x) *
      (((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * dslope (vtxNum x) 0 ε + vtxPdf x ε) -
    CatEarsResidue.poleFactor ε * ((Real.pi : ℂ)⁻¹ * vtxRes e i x)

/-- **[P5.V.1.X9.13]** It vanishes at `0`, and off `0` it is `ε` times the region terms minus their UV value. -/
theorem vtxRegF_facts (e : ℝ) (i : StructFn) {x μ Q : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    vtxRegF e i x μ Q 0 = 0 ∧ ∀ ε : ℂ, ε ≠ 0 → vtxRegF e i x μ Q ε / ε = FR.couplingFactor μ ε 2 * vtxReg e i x Q ε -
      CatEarsResidue.poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ * vtxRes e i x) := by
  obtain ⟨n0, n1⟩ := vtxNum_zero hx hx1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  constructor
  · unfold vtxRegF
    rw [dslope_same, n1.deriv, neg_zero, cpow_zero, one_mul, vtx_residue_sum hx hx1]
    simp only [FR.couplingFactor, CatEarsResidue.poleFactor, mul_zero, cpow_zero, add_zero, Gamma_one, vtxRes]
    field_simp
    ring
  · intro ε hε
    rw [vtxReg_eq e i hx hx1 Q hε]
    unfold vtxRegF
    rw [dslope_of_ne _ hε, slope_def_field, n0]
    field_simp
    ring

/-! ### The three differences -/

/-- **[P5.V.1.X9.d11]** Real cut: exact value minus the region terms, without the coupling. -/
noncomputable def vtxDR (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  -(realJet nf f e i x Q ε / ε) + realReg nf f e i x Q ε - (vtxT e i x Q ε + vtxUR e i x ε)

/-- **[P5.V.1.X9.d12]** Virtual cut: exact value minus the region terms, without the coupling. -/
noncomputable def vtxDV (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  virtNrm (virtC e) ε * vtxLin nf f i x Q virtPol ε - (vtxV e i x Q ε + vtxUV e i x ε)

/-- **[P5.V.1.X9.d13]** Born graph: exact value minus the region term, with the factor of the UV pole. -/
noncomputable def vtxDB (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2) *
    outPsi (edgeDens nf f) (-q.plus) q.minus (vtxW nf f i x Q 0).1 ((vtxW nf f i x Q 0).2 * (T.P.minus : ℂ) ^ 2) 0) - vtxRes e i x

/-- **[P5.V.1.X9.d14]** Exact cuts minus region terms as one function, holomorphic at `0`. -/
noncomputable def vtxRemF (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x μ Q : ℝ) (ε : ℂ) : ℂ :=
  dslope (fun ε => vtxPhi nf f e i x Q μ ε - vtxRegF e i x μ Q ε) 0 ε + vtxPsi nf f e i x Q μ ε

/-- **[P5.V.1.X9.14]** Off `ε = 0` it is the sum of the three differences. -/
theorem vtxRemF_eq (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) {ε : ℂ}
    (hε : ε ≠ 0) : vtxRemF nf f e i x μ Q ε = FR.couplingFactor μ ε 2 * (vtxDR nf f e i x Q ε - -vtxDV nf f e i x Q ε) -
      CatEarsResidue.poleFactor ε / ε * (Real.pi : ℂ)⁻¹ * vtxDB nf f e i x Q := by
  obtain ⟨r0, r1⟩ := vtxRegF_facts e i (μ := μ) (Q := Q) hx hx1
  have hr := r1 ε hε
  have hl : vtxLin nf f i x Q virtPol ε = Gamma (1 + ε) * (vtxLin nf f i x Q virtUJ ε / ε + vtxLin nf f i x Q virtRH ε) := by
    unfold vtxLin
    dsimp only
    rw [virtPol_eq _ _ _ _ _ _ _ hε, virtPol_eq _ _ _ _ _ _ _ hε]
    ring
  unfold vtxRemF
  rw [dslope_of_ne _ hε, slope_def_field, vtxPhi_zero nf f e i hx hQ μ, r0, sub_zero, sub_zero, sub_zero, sub_div, hr]
  unfold vtxDR vtxDV vtxDB vtxPhi vtxPsi vtxReg
  dsimp only
  rw [hl]
  field_simp
  ring

/-- **[P5.V.1.X9.15]** It is holomorphic on a ball that does not depend on `Q`. -/
theorem vtxRemF_holo (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hμ : 0 < μ) :
    ∃ R > (0 : ℝ), ∀ Q, 0 < Q → DifferentiableOn ℂ (vtxRemF nf f e i x μ Q) (Metric.ball 0 R) := by
  obtain ⟨-, aN, aP⟩ := analyticAt_vtxNum hx hx1
  have aD : AnalyticAt ℂ (dslope (vtxNum x) 0) 0 := by obtain ⟨p, hp⟩ := aN; exact hp.dslope_fslope.analyticAt
  have aL : AnalyticAt ℂ (ladN e) 0 := by unfold ladN; exact analyticAt_const.fun_mul analyticAt_wN
  have ac : AnalyticAt ℂ (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 + ε)) 0 := DR.analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero_of_re_pos (by simp))
  have apf : AnalyticAt ℂ CatEarsResidue.poleFactor 0 := by
    have h4 : (4 * Real.pi : ℂ) ∈ slitPlane := by
      rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_mem_slitPlane.2 (by positivity)
    unfold CatEarsResidue.poleFactor
    exact (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id h4)).mul g1
  have ev : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z := fun h =>
    h.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hall := (((((((((ev aD).and (ev aP)).and (ev aL)).and (ev ac)).and (ev g1)).and (ev apf)).and
    (ev (analyticAt_virtNrm (virtC e)))).and (ev (analyticAt_genNorm (virtC e)))).and (ev analyticAt_sinInt.1)).and
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨R, hR, hS⟩ := Metric.mem_nhds_iff.1 hall
  refine ⟨R, hR, fun Q hQ => ?_⟩
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  have hG := struckDens_edge nf f
  have hQ2 : ((Q ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) R, DifferentiableAt ℂ (vtxPhi nf f e i x Q μ) z ∧ DifferentiableAt ℂ (vtxPsi nf f e i x Q μ) z ∧
      DifferentiableAt ℂ (vtxRegF e i x μ Q) z := by
    intro z hz
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, hb⟩ := hS hz
    have hz8 : ‖z‖ < 1 / 8 := mem_ball_zero_iff.1 hb
    obtain ⟨w1, w2⟩ := vtxW_differentiableAt nf f i x Q (hz8.trans (by norm_num))
    have hv : ∀ A B : ℂ, DifferentiableAt ℂ (virtUJ (edgeDens nf f) A B (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
          (-(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus)
          (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus) z ∧
        DifferentiableAt ℂ (virtRH (edgeDens nf f) A B (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
          (-(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus)
          (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus) z := fun A B => by
      obtain ⟨⟨_, j1⟩, ⟨_, r1⟩, ⟨_, s1⟩, ⟨_, u1⟩⟩ := dominated_fams hG (by norm_num) h1 h2 A B
        (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
      exact ⟨(dominated_differentiableAt j1 hz8).neg.add (dominated_differentiableAt u1 hz8),
        (dominated_differentiableAt r1 hz8).add (dominated_differentiableAt s1 hz8)⟩
    have l1 : DifferentiableAt ℂ (vtxLin nf f i x Q virtUJ) z := (w1.mul (hv 1 0).1).add (w2.mul (hv 0 1).1)
    have l2 : DifferentiableAt ℂ (vtxLin nf f i x Q virtRH) z := (w1.mul (hv 1 0).2).add (w2.mul (hv 0 1).2)
    have hc : ∀ m, DifferentiableAt ℂ (fun ε => realC nf f i x Q ε m) z := by
      intro m
      unfold vtxW at w1 w2
      dsimp only at w1 w2
      unfold realC realCoef
      fin_cases m <;> dsimp <;> fun_prop
    have rJ : DifferentiableAt ℂ (realJet nf f e i x Q) z := by
      unfold realJet
      refine d8.mul (((differentiableAt_id.neg.const_cpow (.inl (ofReal_ne_zero.2 h2.ne'))).mul d9).mul
        (DifferentiableAt.fun_sum fun m _ => (hc m).mul ?_))
      obtain ⟨b, hb⟩ := realRes_holo hG (by norm_num) h1 h2 (contDiff_realNc (Pp := (edgeQuarkTarget nf f).P.plus)
        (Pm := (edgeQuarkTarget nf f).P.minus) m).continuous
      exact dominated_differentiableAt hb hz8
    have rR : DifferentiableAt ℂ (realReg nf f e i x Q) z := by
      unfold realReg
      refine d8.mul (DifferentiableAt.fun_sum fun m _ => (hc m).mul ?_)
      obtain ⟨b, hb⟩ := realRest_holo hG (quadDens_edge nf f) (by norm_num) h1 h2 (contDiff_realNc (Pp := (edgeQuarkTarget nf f).P.plus)
        (Pm := (edgeQuarkTarget nf f).P.minus) m)
      exact dominated_differentiableAt hb hz8
    refine ⟨(d4.mul (((d7.mul d5).mul l1).sub rJ)).sub (d6.mul_const _), d4.mul (((d7.mul d5).mul l2).add rR), ?_⟩
    exact ((d4.mul (d3.mul_const _)).mul (((differentiableAt_id.neg.const_cpow (.inl hQ2)).mul d1).add d2)).sub (d6.mul_const _)
  intro z hz
  have h3 : DifferentiableOn ℂ (dslope (fun ε => vtxPhi nf f e i x Q μ ε - vtxRegF e i x μ Q ε) 0) (Metric.ball 0 R) :=
    (differentiableOn_dslope (Metric.ball_mem_nhds 0 hR)).2 fun w hw => ((hd w hw).1.sub (hd w hw).2.2).differentiableWithinAt
  exact (h3 z hz).add (hd z hz).2.1.differentiableWithinAt

/-- **[P5.V.1.X9.16]** Its value at `0` is the limit of the two cuts, `E(Q) - vtxLim`. -/
theorem vtxRemF_zero (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x μ Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hμ : 0 < μ) (hQ : 0 < Q) :
    vtxRemF nf f e i x μ Q 0 = vtxE nf f e i x μ Q - vtxLim e i x Q μ := by
  obtain ⟨R, hR, hd⟩ := vtxRemF_holo nf f e i hx hx1 hμ
  obtain ⟨r0, r1⟩ := vtxRegF_facts e i (μ := μ) (Q := Q) hx hx1
  obtain ⟨⟨p, hp⟩, a2⟩ := analyticAt_vtxPhi nf f e i hx hQ hμ
  have hc : Tendsto (vtxRemF nf f e i x μ Q) (𝓝[≠] 0) (𝓝 (vtxRemF nf f e i x μ Q 0)) :=
    ((hd Q hQ).differentiableAt (Metric.ball_mem_nhds 0 hR)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF : Tendsto (vtxFun nf f e i x Q μ) (𝓝[≠] 0) (𝓝 (vtxE nf f e i x μ Q)) := by
    have h0 : vtxFun nf f e i x Q μ 0 = vtxE nf f e i x μ Q := by unfold vtxFun vtxE; rw [dslope_same]
    rw [← h0]
    exact (hp.dslope_fslope.analyticAt.add a2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc ((hF.sub (vtx_region_limit e i hx hx1 hμ Q hQ)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  rw [← r1 ε hε0]
  unfold vtxFun vtxRemF
  rw [dslope_of_ne _ hε0, dslope_of_ne _ hε0, slope_def_field, slope_def_field, r0, vtxPhi_zero nf f e i hx hQ μ]
  ring

/-- **[P5.V.1.X9.17] The first vertex order from bounds at `ε ≠ 0`.** If for both structure functions and every `0 < x < 1` the exact
real cut, the exact virtual cut and the exact Born graph minus their region terms are small at `ε ≠ 0` ([P5.V.1.X9.d9]), then
[P5.V.1.X4.d10] holds for the first order. -/
theorem exactVertexLimit_first (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf)
    (h : ∀ (i : StructFn) (x : ℝ), 0 < x → x < 1 → EpsSmall (vtxDR th.nf f (th.charge f) i x) ∧
      EpsSmall (vtxDV th.nf f (th.charge f) i x) ∧ EpsSmall fun Q _ => vtxDB th.nf f (th.charge f) i x Q) :
    ExactVertexLimit th f (fun σV σH => (outerLeftG f).relabel σV σH) (fun σV σH => (vertexG f).relabel σV σH) := by
  intro i x μ hμ σV σH
  obtain ⟨hx, hx1⟩ := x.2
  refine ⟨vtxE th.nf f (th.charge f) i x μ, ?_, fun Q hQ => vtxExact_tendsto th hξ f _ i hx hQ hμ σV σH⟩
  obtain ⟨hR, hV, hB⟩ := h i x hx hx1
  obtain ⟨R, hR0, hd⟩ := vtxRemF_holo th.nf f (th.charge f) i hx hx1 hμ
  have hne : ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) (1 / 2) \ {0} → ε ≠ 0 ∧ ‖ε‖ ≤ 1 / 2 := fun h => ⟨h.2, mem_closedBall_zero_iff.1 h.1⟩
  have c1 : Continuous fun ε : ℂ => FR.couplingFactor μ ε 2 := by
    unfold FR.couplingFactor
    exact (by fun_prop : Continuous fun ε : ℂ => ((2 : ℕ) : ℂ) * ε).const_cpow (.inl (ofReal_ne_zero.2 hμ.ne'))
  have c2 : ContinuousOn (fun ε : ℂ => CatEarsResidue.poleFactor ε / ε * (Real.pi : ℂ)⁻¹) (Metric.closedBall 0 (1 / 2) \ {0}) := by
    intro ε hε
    obtain ⟨h0, h1⟩ := hne hε
    have hG : ContinuousAt (fun ε : ℂ => Gamma (1 + ε)) ε := by
      refine ContinuousAt.comp (f := fun ε : ℂ => 1 + ε) (g := Gamma) (differentiableAt_Gamma _ fun m hm => ?_).continuousAt (by fun_prop)
      have h2 := congrArg re hm
      simp at h2
      have h3 := (abs_le.1 ((abs_re_le_norm ε).trans h1)).1
      have h4 : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have h4 : (4 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    unfold CatEarsResidue.poleFactor
    exact (((((continuousAt_const.mul (continuousAt_id.const_cpow (.inl h4))).mul hG).div continuousAt_id h0).mul
      continuousAt_const)).continuousWithinAt
  have hV' : EpsSmall fun Q ε => -vtxDV th.nf f (th.charge f) i x Q ε := by
    have := hV.mul (c := fun _ => -1) continuousOn_const
    simpa only [neg_one_mul] using this
  have hS := ((hR.sub hV').mul c1.continuousOn).sub (hB.mul c2)
  obtain ⟨p, hp, hO⟩ := hS.at_zero hR0 (f := fun Q => vtxRemF th.nf f (th.charge f) i x μ Q)
    ((eventually_gt_atTop 0).mono hd) ((eventually_gt_atTop 0).mono fun Q hQ ε hε _ => vtxRemF_eq th.nf f (th.charge f) i hx hx1 hQ μ hε)
  refine ⟨p, hp, 0, (hO.congr' ((eventually_gt_atTop 0).mono fun Q hQ => vtxRemF_zero th.nf f (th.charge f) i hx hx1 hμ hQ)
    ((eventually_gt_atTop 0).mono fun Q hQ => ?_))⟩
  have hm : (edgeQuarkTarget th.nf f).m = 1 := rfl
  change Q ^ (-p) = powerScale _ p 0 Q
  unfold powerScale
  rw [hm, pow_zero, mul_one, Real.div_rpow zero_le_one (le_of_lt hQ), Real.one_rpow, Real.rpow_neg (le_of_lt hQ), one_div]

end DISFact.NonVac
