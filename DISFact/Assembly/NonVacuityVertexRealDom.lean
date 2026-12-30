import DISFact.Assembly.NonVacuityVertexRealHard
import DISFact.Assembly.NonVacuityLadderBoundMap

/-!
# [P5.V.1.X7.5] The two-cut term at `η > 0`: hard loop, Fubini, and polar coordinates

For a continuous kernel the integrand over `(k⁺, k_T)`, `y`, `r`, `w` is bounded with bounded support. In polar coordinates
`r = √s sin θ`, `w = √s cos θ`, `s = 2Xσ`, the factor `1/X` is the Jacobian, and `σ = s/(2X)` is the part of `K⁻` above its minimum.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR _root_.DISFact.GE
open scoped ENNReal

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} {Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-- **[P5.V.1.X7.d8]** The physical region: `k⁺ < 1` and `k⁻ < 0`. -/
def GenSupp (x qm : ℝ) (p : LF.Momentum) (s : ℝ) : Prop := p.1 < 1 ∧ s + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm

/-- **[P5.V.1.X7.d9]** A box that contains the arguments of the kernel on the physical region. -/
def genBox (qm : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 qm ×ˢ (Icc 0 1 ×ˢ (Icc 0 qm ×ˢ Icc 0 (2 * qm))))

/-- **[P5.V.1.X7.5a]** The arguments of the kernel lie in the box. -/
theorem genPt_mem (hx : 0 < x) (hq : 0 < qm) {p : LF.Momentum} (hX : 0 < p.1 - x) {y s w : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hs : 0 ≤ s) (hw : w ^ 2 ≤ s) (h : GenSupp x qm p s) : genPt x p y s w ∈ genBox qm := by
  obtain ⟨c1, c2⟩ := lcm'_mem (m := ‖p.2‖) hX hy.1.le hy.2.le hw
  have h1y : 0 < 1 - y := sub_pos.2 hy.2
  have h4 : (s + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) ≤ qm := by rw [div_le_iff₀ (by linarith)]; linarith [h.2]
  have h5 := h.1
  have h6 : 0 ≤ (s + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) := div_nonneg (by positivity) (by linarith)
  have h7 : s ≤ 2 * qm := by nlinarith [h.2, sq_nonneg ‖p.2‖]
  have h8 : 0 ≤ (1 - y) * (p.1 - x) := mul_nonneg h1y.le hX.le
  exact ⟨⟨h8, show (1 - y) * (p.1 - x) ≤ 1 by nlinarith [hy.1]⟩, ⟨c1, c2.trans h4⟩, ⟨hX.le, show p.1 - x ≤ 1 by linarith⟩,
    ⟨h6, h4⟩, ⟨hs, h7⟩⟩

/-- **[P5.V.1.X7.5b]** A continuous kernel is bounded on the box. -/
theorem genBox_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ × ℝ × ℝ × ℝ → E} (hg : Continuous g) (qm : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ genBox qm, ‖g q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))) :
    IsCompact (genBox qm)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun q hq => (hC q hq).trans (le_max_left _ _)⟩

/-- **[P5.V.1.X7.5c]** The density vanishes outside the physical region. -/
theorem dens_zero (hG : StruckDens G M L) {p : LF.Momentum} (hX : 0 < p.1 - x) {s : ℝ} (h : ¬ GenSupp x qm p s) :
    G p.1 ((s + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm) p.2 = 0 := by
  by_cases h1 : p.1 < 1
  · have h2 : 2 * (p.1 - x) * qm ≤ s + ‖p.2‖ ^ 2 := not_lt.1 fun h3 => h ⟨h1, h3⟩
    rw [hG.minus]
    rw [sub_nonneg, le_div_iff₀ (by linarith)]
    linarith
  · exact hG.edge _ _ _ (not_lt.1 h1)

/-- **[P5.V.1.X7.5d] Density times continuous kernel is bounded**, with bounded support. -/
theorem genH_bound (hG : StruckDens G M L) (hx : 0 < x) (hq : 0 < qm) (hK : Continuous Ker) :
    ∃ C, 0 ≤ C ∧ (∀ p y r w, 0 < p.1 - x → y ∈ Ioo (0 : ℝ) 1 → ‖genH G Ker x qm p y r w‖ ≤ C) ∧
      ∀ p y r w, 0 < p.1 - x → ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) → genH G Ker x qm p y r w = 0 := by
  obtain ⟨C, hC, hb⟩ := genBox_bound hK qm
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG.bdd 0 0 0)
  have hz : ∀ (p : LF.Momentum) (y r w : ℝ), 0 < p.1 - x → ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) →
      genH G Ker x qm p y r w = 0 := fun p y r w hX h => by
    unfold genH; rw [dens_zero hG hX h, zero_mul]
  refine ⟨M * C, by positivity, fun p y r w hX hy => ?_, hz⟩
  by_cases h : p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  swap
  · rw [hz p y r w hX h, norm_zero]; positivity
  unfold genH
  rw [norm_mul]
  exact mul_le_mul (hG.bdd _ _ _) (hb _ (genPt_mem hx hq hX hy (by positivity) (by nlinarith [sq_nonneg r]) h)) (norm_nonneg _) hM

/-- **[P5.V.1.X7.5e]** Joint measurability. -/
theorem measurable_genH (hG : StruckDens G M L) (hK : Measurable Ker) :
    Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => genH G Ker x qm q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold genH
  refine Measurable.mul (measurable_ladG (x := x) (qm := qm) hG) (hK.comp ?_)
  unfold genPt
  exact (measurable_ladCp (x := x)).prodMk ((measurable_lcm' (x := x)).prodMk (by fun_prop))

/-- **[P5.V.1.X7.5.b1]** The bound at fixed `p` and `y`. -/
theorem genH_le_B2 {C : ℝ} {p : LF.Momentum} (hX : 0 < p.1 - x) (hx : 0 < x) (hq : 0 < qm) {y : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ r w, ‖genH G Ker x qm p y r w‖ ≤ C)
    (h2 : ∀ r w, ¬ (p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm) → genH G Ker x qm p y r w = 0)
    {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) {r : ℝ} (hr : 0 < r) (w : ℝ) :
    ‖(r : ℂ) ^ (-2 * ε) * genH G Ker x qm p y r w‖ ≤ C * ladB2 qm (r, w) := by
  have hB : 0 ≤ ladB2 qm (r, w) := by
    unfold ladB2
    refine mul_nonneg (indicator_nonneg (fun r hr => ?_) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have := Real.rpow_nonneg hr.1.le (-(1 / 2)); positivity
  by_cases h : p.1 < 1 ∧ w ^ 2 + r ^ 2 + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  swap
  · rw [h2 r w h, mul_zero, norm_zero]; positivity
  have h3 : w ^ 2 + r ^ 2 < 2 * qm := by nlinarith [h.1, h.2, sq_nonneg ‖p.2‖]
  have h4 : r < 2 * qm + 1 := by nlinarith [sq_nonneg w, sq_nonneg (r - 1)]
  have h5 : |w| ≤ 2 * qm + 1 := by
    have := sq_abs w
    nlinarith [sq_nonneg r, sq_nonneg (|w| - 1)]
  unfold ladB2
  dsimp only
  rw [indicator_of_mem (show r ∈ Ioo 0 (2 * qm + 1) from ⟨hr, h4⟩), indicator_of_mem (abs_le.1 h5 : w ∈ Icc _ _), mul_one,
    norm_mul, mul_comm]
  exact mul_le_mul (h1 r w) (norm_rpow_le hq hε hr h4) (norm_nonneg _) hC

/-- **[P5.V.1.X7.5.b2]** The integrand at fixed `p` and `y` is integrable, and [P5.V.1.L7.d2] is its integral. -/
theorem genIn_eq (hG : StruckDens G M L) (hx : 0 < x) (hq : 0 < qm) (hK : Continuous Ker) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4)
    {p : LF.Momentum} (hX : 0 < p.1 - x) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm p y q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) ∧
    genIn G Ker x qm ε p y = ∫ q : ℝ × ℝ, (q.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm p y q.1 q.2
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨C, hC, b1, b2⟩ := genH_bound hG hx hq hK
  have hm : Measurable fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm p y q.1 q.2 :=
    ((measurable_ofReal.comp measurable_fst).pow_const _).mul
      ((measurable_genH (x := x) (qm := qm) hG hK.measurable).comp (f := fun q : ℝ × ℝ => (p, y, q.1, q.2)) (by fun_prop))
  have hae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  have hI : Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm p y q.1 q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrable_ladB2 hq).const_mul C).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae] with q hq'
    exact genH_le_B2 hX hx hq hC (fun r w => b1 p y r w hX hy) (fun r w => b2 p y r w hX) hε hq' q.2
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI, genIn]
  simp only [integral_const_mul]

/-- **[P5.V.1.X7.5.b]** At fixed `p` the integral over `r` and `w` is bounded and continuous in `0 < y < 1`. -/
theorem genIn_cont (hG : StruckDens G M L) (hx : 0 < x) (hq : 0 < qm) (hK : Continuous Ker) {ε : ℂ}
    (hε : |ε.re| ≤ 1 / 4) {p : LF.Momentum} (hX : 0 < p.1 - x) :
    ContinuousOn (genIn G Ker x qm ε p) (Ioo 0 1) ∧ ∃ C, ∀ y ∈ Ioo (0 : ℝ) 1, ‖genIn G Ker x qm ε p y‖ ≤ C := by
  obtain ⟨C, hC, b1, b2⟩ := genH_bound hG hx hq hK
  have hae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
  have hB := (integrable_ladB2 hq).const_mul C
  have hbd : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      ‖(q.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm p y q.1 q.2‖ ≤ C * ladB2 qm q := fun y hy => by
    filter_upwards [hae] with q hq'
    exact genH_le_B2 hX hx hq hC (fun r w => b1 p y r w hX hy) (fun r w => b2 p y r w hX) hε hq' q.2
  constructor
  · refine ContinuousOn.congr ?_ fun y hy => (genIn_eq hG hx hq hK hε hX hy).2
    refine continuousOn_of_dominated (fun y hy => (genIn_eq hG hx hq hK hε hX hy).1.aestronglyMeasurable) hbd hB
      (Eventually.of_forall fun q => Continuous.continuousOn ?_)
    have h2 : Continuous fun y : ℝ => genPt x p y (q.2 ^ 2 + q.1 ^ 2) q.2 := by unfold genPt lcm'; fun_prop
    unfold genH
    exact continuous_const.mul (continuous_const.mul (hK.comp h2))
  · refine ⟨∫ q, C * ladB2 qm q ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), fun y hy => ?_⟩
    rw [(genIn_eq hG hx hq hK hε hX hy).2]
    exact norm_integral_le_of_norm_le hB (hbd y hy)

/-! ### The total integral -/

/-- **[P5.V.1.X7.d10]** The integrand over `p`, `y`, `r`, `w`. -/
noncomputable def genF (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (ε : ℂ)
    (q : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℂ :=
  (if 0 < q.1.1 - x then (((q.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * (((q.2.1 * (1 - q.2.1) : ℝ) : ℂ) ^ (-ε) *
    ((q.2.2.1 : ℂ) ^ (-2 * ε) * genH G Ker x qm q.1 q.2.1 q.2.2.1 q.2.2.2))

/-- **[P5.V.1.X7.5.c] The integrable bound** of the integrand, uniform in `|Re ε| ≤ 1/4`. -/
theorem genF_dom (hG : StruckDens G M L) (hx : 0 < x) (hq : 0 < qm) (hK : Continuous Ker) :
    ∃ B : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ, Integrable B ladMu ∧ ∀ᵐ q ∂ladMu, ∀ ε : ℂ, |ε.re| ≤ 1 / 4 →
      ‖genF G Ker x qm ε q‖ ≤ B q := by
  obtain ⟨C, hC, b1, b2⟩ := genH_bound hG hx hq hK
  refine ⟨fun q => outDom x qm 1 q.1 * (ladBy q.2.1 * (C * ladB2 qm q.2.2)),
    (integrable_outDom hq (by norm_num)).mul_prod (integrable_ladBy.mul_prod ((integrable_ladB2 hq).const_mul C)), ?_⟩
  filter_upwards [ladMu_ae] with q hq' ε hε
  obtain ⟨hy, hr⟩ := hq'
  have hB : 0 ≤ ladB2 qm q.2.2 := by
    unfold ladB2
    refine mul_nonneg (indicator_nonneg (fun r hr => ?_) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    have := Real.rpow_nonneg hr.1.le (-(1 / 2)); positivity
  have hy0 : 0 ≤ ladBy q.2.1 := Real.rpow_nonneg (mul_nonneg hy.1.le (sub_pos.2 hy.2).le) _
  have ho : 0 ≤ outDom x qm 1 q.1 := by
    unfold outDom; split_ifs with h
    · exact Real.rpow_nonneg h.1.1.le _
    · exact le_rfl
  have hR : 0 ≤ outDom x qm 1 q.1 * (ladBy q.2.1 * (C * ladB2 qm q.2.2)) := by positivity
  unfold genF
  split_ifs with hX
  swap
  · rw [zero_mul, norm_zero]; exact hR
  by_cases h : q.1.1 < 1 ∧ q.2.2.2 ^ 2 + q.2.2.1 ^ 2 + ‖q.1.2‖ ^ 2 < 2 * (q.1.1 - x) * qm
  swap
  · rw [b2 q.1 q.2.1 q.2.2.1 q.2.2.2 hX h]; simpa using hR
  have h3 : outDom x qm 1 q.1 = (q.1.1 - x)⁻¹ := by
    unfold outDom
    rw [ite_eq_left ⟨⟨hX, h.1⟩, by nlinarith [h.2, sq_nonneg q.2.2.2, sq_nonneg q.2.2.1]⟩, Real.rpow_neg_one]
  rw [norm_mul, norm_mul, h3, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hX)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hX).le
  exact mul_le_mul (norm_ypow_le hε hy) (genH_le_B2 hX hx hq hC (fun r w => b1 q.1 q.2.1 r w hX hy)
    (fun r w => b2 q.1 q.2.1 r w hX) hε hr q.2.2.2) (norm_nonneg _) hy0

/-- **[P5.V.1.X7.5.c2]** The integrand is measurable. -/
theorem measurable_genF (hG : StruckDens G M L) (hK : Continuous Ker) (ε : ℂ) : Measurable (genF G Ker x qm ε) := by
  unfold genF
  refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const) ?_
  exact ((measurable_ofReal.comp (by fun_prop)).pow_const _).mul
    (((measurable_ofReal.comp (by fun_prop)).pow_const _).mul (measurable_genH (x := x) (qm := qm) hG hK.measurable))

/-- **[P5.V.1.X7.5.d] Fubini:** the total integral as iterated integral over `p`, `y`, and [P5.V.1.L7.d2]. -/
theorem integral_genF (hG : StruckDens G M L) (hx : 0 < x) (hq : 0 < qm) (hK : Continuous Ker) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) :
    ∫ q, genF G Ker x qm ε q ∂ladMu = ∫ p : LF.Momentum, if 0 < p.1 - x then
      (((p.1 - x)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * genIn G Ker x qm ε p y else 0 := by
  obtain ⟨B, hB, hb⟩ := genF_dom hG hx hq hK
  have hI : Integrable (genF G Ker x qm ε) ladMu :=
    hB.mono' (measurable_genF hG hK ε).aestronglyMeasurable (hb.mono fun q h => h ε hε)
  unfold ladMu at hI ⊢
  rw [integral_prod _ hI]
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_right_ae] with p hp
  split_ifs with hX
  swap
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    simp only [genF]
    rw [ite_eq_right hX, zero_mul]; rfl
  rw [integral_prod _ hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [(genIn_eq hG hx hq hK hε hX hy).2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [genF]
  rw [ite_eq_left hX]

/-! ### The hard loop -/

/-- **[P5.V.1.X7.5f]** The value of the hard loop at fixed target leg, `η > 0`, `-1/4 ≤ Re ε < 0`. -/
theorem gen_hardValueOne {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg hr : Fin Γ.g.nH} {a s : ℤ} {f : Fin nf}
    {x qm : ℝ} {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ} (F : CutForm t k j hq hg a s (-x) qm Pre) {T' : TargetSubgraph nf}
    (hT : T' = edgeQuarkTarget nf f) {Ker : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) Ker) {cst : ℂ}
    (hx : 0 < x) (hqm : 0 < qm) (r1 : t.route.loopCoeff hr k = a)
    (r2 : t.route.loopCoeff hr j = -s) (r3 : t.route.qCoeff hr = -t.route.qCoeff hg)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0) (hε' : |ε.re| ≤ 1 / 4)
    (hPre : OnShellPre Pre (T'.treeQuarkDensity f) Ker x qm cst ε η) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      genNorm cst ε * if 0 < ((a : ℝ) • z ⟨k, F.ne⟩).1 - x then
        (((((a : ℝ) • z ⟨k, F.ne⟩).1 - x)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
          genIn (edgeDens nf f) Ker x qm ε ((a : ℝ) • z ⟨k, F.ne⟩) y else 0 := by
  set p : LF.Momentum := (a : ℝ) • z ⟨k, F.ne⟩ with hp
  have hXp : a * (z ⟨k, F.ne⟩).1 + -x = p.1 - x := by rw [hp]; simp [sub_eq_add_neg]
  let g : ℝ → ℂ := fun y => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * genIn (edgeDens nf f) Ker x qm ε p y
  let G : ℝ → ℂ := fun lp => genNorm cst ε / ((p.1 - x : ℝ) : ℂ) ^ 2 * g (lp / (p.1 - x))
  by_cases hX : 0 < p.1 - x
  swap
  · rw [ite_eq_right hX, mul_zero, F.hardValueOne_eq z (neg_lt_zero.2 hx) r1 r2 r3 (G := fun _ => 0) (C := 0) ?_ ?_ ?_,
      hXp, ite_eq_right hX]
    · intro l0 hl; rw [hXp] at hl; exact absurd (hl.1.trans hl.2) hX
    · exact continuousOn_const
    · simp
  obtain ⟨c1, C, c2⟩ := genIn_cont (struckDens_edge nf f) hx hqm hK.continuous hε' hX
  have hy : ∀ lp ∈ Ioo (0 : ℝ) (p.1 - x), lp / (p.1 - x) ∈ Ioo (0 : ℝ) 1 := fun lp h =>
    ⟨div_pos h.1 hX, (div_lt_one hX).2 h.2⟩
  have hgc : ContinuousOn g (Ioo 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const fun y h => ?_) c1
    exact ofReal_mem_slitPlane.2 (mul_pos h.1 (sub_pos.2 h.2))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (c2 (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hgb : ∀ y ∈ Ioo (0 : ℝ) 1, ‖g y‖ ≤ 1 * C := fun y h => by
    have h0 : 0 < y * (1 - y) := mul_pos h.1 (sub_pos.2 h.2)
    simp only [g]
    rw [norm_mul]
    refine mul_le_mul ?_ (c2 y h) (norm_nonneg _) zero_le_one
    rw [norm_cpow_eq_rpow_re_of_pos h0]
    exact Real.rpow_le_one h0.le (by nlinarith [h.1, h.2]) (by simp; linarith)
  rw [F.hardValueOne_eq z (neg_lt_zero.2 hx) r1 r2 r3 (G := G) (C := ‖genNorm cst ε / ((p.1 - x : ℝ) : ℂ) ^ 2‖ * (1 * C))
    ?_ ?_ ?_]
  · rw [hXp, ite_eq_left hX, ite_eq_left hX]
    have h1 := intervalIntegral.integral_comp_div (a := 0) (b := p.1 - x) g hX.ne'
    rw [zero_div, div_self hX.ne', real_smul] at h1
    have h2 : ∫ y in (0 : ℝ)..1, g y = ∫ y in Ioo (0 : ℝ) 1, g y := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp only [G]
    rw [intervalIntegral.integral_const_mul, h1, h2]
    have hXc : ((p.1 - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    rw [ofReal_inv]
    field_simp
    rfl
  · intro l0 hl
    exact gen_hardPlus F hT hK z hη hε hPre (X := p.1 - x) hXp.symm rfl hl.1 (hl.2.trans_eq hXp)
  · rw [hXp]
    exact continuousOn_const.mul (hgc.comp (by fun_prop) hy)
  · rw [hXp]
    intro lp h
    simp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hgb _ (hy lp h)) (norm_nonneg _)

/-! ### Polar coordinates -/

/-- **[P5.V.1.X7.d11]** The measure on `(p, y, σ, θ)`. -/
noncomputable def polMu : Measure (LF.Momentum × (ℝ × (ℝ × ℝ))) :=
  (volume : Measure LF.Momentum).prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))))

/-- **[P5.V.1.X7.d12]** The old variables as functions of the new ones: `r = √(2Xσ) sin θ`, `w = √(2Xσ) cos θ`. -/
noncomputable def polPhi (x : ℝ) (v : LF.Momentum × (ℝ × (ℝ × ℝ))) : LF.Momentum × (ℝ × (ℝ × ℝ)) :=
  (v.1, (v.2.1, (Real.sqrt (2 * (v.1.1 - x) * v.2.2.1) * Real.sin v.2.2.2, Real.sqrt (2 * (v.1.1 - x) * v.2.2.1) * Real.cos v.2.2.2)))

/-- **[P5.V.1.X7.5g]** -/
theorem measurable_polPhi (x : ℝ) : Measurable (polPhi x) := by unfold polPhi; fun_prop

/-- **[P5.V.1.X7.5h]** The change of variables at fixed `p`, for nonnegative functions. -/
theorem lint_pol {X : ℝ} (hX : 0 < X) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal X⁻¹ * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, f (r, w) = ∫⁻ σ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      f (Real.sqrt (2 * X * σ) * Real.sin θ, Real.sqrt (2 * X * σ) * Real.cos θ) := by
  rw [lint_half_polar hf]
  have h1 : ∀ R : ℝ, ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal R * f (R * Real.sin θ, R * Real.cos θ) =
      ENNReal.ofReal R * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, f (R * Real.sin θ, R * Real.cos θ) := fun R =>
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp only [h1]
  rw [lint_radius hX 0 0 fun R => ∫⁻ θ in Ioo (0 : ℝ) Real.pi, f (R * Real.sin θ, R * Real.cos θ),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hX.ne', ENNReal.ofReal_one, one_mul]
  have e : {u : ℝ | 0 < 2 * X * (u + 0)} = Ioi 0 := by
    ext u
    simp only [add_zero, mem_ofPred_eq, mem_Ioi]
    exact mul_pos_iff_of_pos_left (by positivity)
  rw [e]
  simp only [add_zero, sub_zero]

/-- **[P5.V.1.X7.5i] The change of variables**, with integrability. -/
theorem integral_polPhi (x : ℝ) {F : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℂ} (hF : Measurable F) :
    ∫ v, (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * F v ∂ladMu =
      ∫ v in {v | 0 < v.1.1 - x}, F (polPhi x v) ∂polMu := by
  set d : LF.Momentum × (ℝ × (ℝ × ℝ)) → NNReal := fun v => if 0 < v.1.1 - x then Real.toNNReal (v.1.1 - x)⁻¹ else 0 with hd
  have hdm : Measurable d := Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hS : MeasurableSet {v : LF.Momentum × (ℝ × (ℝ × ℝ)) | 0 < v.1.1 - x} := measurableSet_lt measurable_const (by fun_prop)
  have hde : ∀ v, d v • F v = (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * F v := fun v => by
    simp only [hd]
    split_ifs with h
    · rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_pos.2 h).le, real_smul]
    · simp
  have hmap : (polMu.restrict {v | 0 < v.1.1 - x}).map (polPhi x) = ladMu.withDensity fun v => (d v : ℝ≥0∞) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (measurable_polPhi x), lintegral_withDensity_eq_lintegral_mul _ hdm.coe_nnreal_ennreal hg,
      ← lintegral_indicator hS]
    have m1 : Measurable ({v : LF.Momentum × (ℝ × (ℝ × ℝ)) | 0 < v.1.1 - x}.indicator fun v => g (polPhi x v)) :=
      (hg.comp (measurable_polPhi x)).indicator hS
    have m2 : Measurable ((fun v => (d v : ℝ≥0∞)) * g) := hdm.coe_nnreal_ennreal.mul hg
    unfold polMu ladMu
    rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun p => ?_
    refine (lintegral_prod _ (m1.comp measurable_prodMk_left).aemeasurable).trans
      (Eq.trans ?_ (lintegral_prod _ (m2.comp measurable_prodMk_left).aemeasurable).symm)
    refine lintegral_congr fun y => ?_
    by_cases hX : 0 < p.1 - x
    · have e1 : ∀ z : ℝ × ℝ, {v : LF.Momentum × (ℝ × (ℝ × ℝ)) | 0 < v.1.1 - x}.indicator (fun v => g (polPhi x v)) (p, (y, z)) =
          g (polPhi x (p, (y, z))) := fun z => indicator_of_mem (by exact hX) _
      have e2 : ∀ z : ℝ × ℝ, ((fun v => (d v : ℝ≥0∞)) * g) (p, (y, z)) = ENNReal.ofReal (p.1 - x)⁻¹ * g (p, (y, z)) := fun z => by
        simp only [Pi.mul_apply, hd, hX, ite_true]; rfl
      have m3 : Measurable fun z : ℝ × ℝ => g (p, (y, z)) := hg.comp (by fun_prop)
      refine (lintegral_congr fun z => e1 z).trans (Eq.trans ?_ (lintegral_congr fun z => e2 z).symm)
      rw [lintegral_const_mul _ m3, lintegral_prod _ m3.aemeasurable, lint_pol hX m3]
      exact lintegral_prod _ ((hg.comp (measurable_polPhi x)).comp (by fun_prop : Measurable fun z : ℝ × ℝ => (p, (y, z)))).aemeasurable
    · have e1 : ∀ z : ℝ × ℝ, {v : LF.Momentum × (ℝ × (ℝ × ℝ)) | 0 < v.1.1 - x}.indicator (fun v => g (polPhi x v)) (p, (y, z)) = 0 :=
        fun z => indicator_of_notMem (by exact hX) _
      have e2 : ∀ z : ℝ × ℝ, ((fun v => (d v : ℝ≥0∞)) * g) (p, (y, z)) = 0 := fun z => by
        simp only [Pi.mul_apply, hd, hX, ite_false, ENNReal.coe_zero, zero_mul]
      exact (lintegral_congr fun z => e1 z).trans (Eq.trans (by simp only [lintegral_zero]) (lintegral_congr fun z => e2 z).symm)
  rw [← integral_map (measurable_polPhi x).aemeasurable hF.aestronglyMeasurable, hmap, integral_withDensity_eq_integral_smul hdm]
  exact integral_congr_ae (Eventually.of_forall fun v => (hde v).symm)

end DISFact.NonVac
