import DISFact.Assembly.HardKernelRegionLim
import DISFact.Assembly.HardKernelRelabelValue
import DISFact.Assembly.BornCheckAssembly

/-!
# The kernels of the real cuts are analytic families (P4.h13.reg.d)

The four partonic real-emission values and `realC2Coeff` [G.37.R14] satisfy the hypotheses of the continued limit
[P4.h13.reg.d] on `0 < ‖ε‖ < 1`. With the tree PDF this gives the form that the region terms of the real cuts need.
-/

namespace DISFact.RegionLim

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-- **[P4.h13.reg.d14]** Analytic for `0 < ‖ε‖ < 1` and meromorphic at `0`. -/
def Mild (g : ℂ → ℂ) : Prop := MeromorphicAt g 0 ∧ ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → AnalyticAt ℂ g ε

/-- **[P4.h13.reg.d14a]** Analytic on the unit ball. -/
theorem Mild.of_analytic {g : ℂ → ℂ} (h : ∀ ε : ℂ, ‖ε‖ < 1 → AnalyticAt ℂ g ε) : Mild g :=
  ⟨(h 0 (by simp)).meromorphicAt, fun ε _ h1 => h ε h1⟩

/-- **[P4.h13.reg.d14b]** Products. -/
theorem Mild.mul {g h : ℂ → ℂ} (hg : Mild g) (hh : Mild h) : Mild fun ε => g ε * h ε :=
  ⟨hg.1.fun_mul hh.1, fun ε h0 h1 => (hg.2 ε h0 h1).fun_mul (hh.2 ε h0 h1)⟩

/-- **[P4.h13.reg.d14c]** Sums. -/
theorem Mild.add {g h : ℂ → ℂ} (hg : Mild g) (hh : Mild h) : Mild fun ε => g ε + h ε :=
  ⟨hg.1.fun_add hh.1, fun ε h0 h1 => (hg.2 ε h0 h1).fun_add (hh.2 ε h0 h1)⟩

/-- **[P4.h13.reg.d14d]** Only the values for `0 < ‖ε‖ < 1` matter. -/
theorem Mild.congr {g h : ℂ → ℂ} (hg : Mild g) (e : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → h ε = g ε) : Mild h := by
  have hb : ∀ ε : ℂ, ‖ε‖ < 1 → Metric.ball (0 : ℂ) 1 ∈ 𝓝 ε := fun ε h1 =>
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)
  refine ⟨hg.1.congr ?_, fun ε h0 h1 => (hg.2 ε h0 h1).congr ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hb 0 (by simp))] with ε h0 h1
    exact (e ε h0 (mem_ball_zero_iff.1 h1)).symm
  · filter_upwards [isOpen_ne.mem_nhds h0, hb ε h1] with ε' h0' h1'
    exact (e ε' h0' (mem_ball_zero_iff.1 h1')).symm

/-- **[P4.h13.reg.d14e]** Polynomials and other entire functions. -/
theorem Mild.of_diff {g : ℂ → ℂ} (h : Differentiable ℂ g) : Mild g :=
  .of_analytic fun ε _ => h.analyticAt ε

/-- **[P4.h13.reg.d14f]** `Γ(a − ε)` with `Re a ≥ 1` is analytic on the unit ball. -/
theorem mild_Gamma {a : ℂ} (ha : 1 ≤ a.re) : Mild fun ε => Gamma (a - ε) := by
  refine .of_analytic fun ε h1 => ?_
  have hre := (abs_lt.1 ((abs_re_le_norm ε).trans_lt h1)).2
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hG : AnalyticAt ℂ Gamma (a - ε) := by
    refine DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re}) (fun w hw => ?_) (ho.mem_nhds (by
      change 0 < (a - ε).re; rw [sub_re]; linarith))
    refine (differentiableAt_Gamma _ fun m hm => ?_).differentiableWithinAt
    have h2 : 0 < w.re := hw
    rw [hm] at h2
    simp at h2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact AnalyticAt.comp (g := Gamma) (f := fun ε : ℂ => a - ε) hG (analyticAt_const.sub analyticAt_id)

/-- **[P4.h13.reg.d14g]** `Γ(−ε)` has its only pole of the unit ball at `0`. -/
theorem mild_Gamma_neg : Mild fun ε => Gamma (-ε) := by
  have h1 : Mild fun ε : ℂ => (-ε)⁻¹ :=
    ⟨analyticAt_id.neg.meromorphicAt.inv, fun ε h0 _ => analyticAt_id.neg.inv (neg_ne_zero.2 h0)⟩
  refine (h1.mul (mild_Gamma (a := 1) (by simp))).congr fun ε h0 _ => ?_
  have h := Gamma_add_one (-ε) (neg_ne_zero.2 h0)
  rw [show (1 : ℂ) - ε = -ε + 1 by ring, h, inv_mul_cancel_left₀ (neg_ne_zero.2 h0)]

/-- **[P4.h13.reg.d14h]** `1/Γ` of an entire argument. -/
theorem mild_inv_Gamma {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Mild fun ε => (Gamma (g ε))⁻¹ :=
  .of_diff (differentiable_one_div_Gamma.comp hg)

/-- **[P4.h13.reg.d14i]** `1/(2 − 2ε)`. -/
theorem mild_inv_two : Mild fun ε : ℂ => (2 - 2 * ε)⁻¹ := by
  refine .of_analytic fun ε h1 => ?_
  have hne : (2 - 2 * ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  exact (Differentiable.analyticAt (by fun_prop) ε).inv hne

/-- **[P4.h13.reg.d14j]** Powers `c^{g(ε)}` with `c > 0`. -/
theorem mild_cpow {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Mild fun ε => c ^ g ε :=
  .of_diff (hg.const_cpow (Or.inl hc))

/-- **[P4.h13.reg.d15.all]** The common form of the profiles [P4.h13.v3.all] with entire coefficients. -/
theorem mild_profile_all (i : StructFn) (e : ℝ) {μ Q z : ℝ} (hμ : 0 < μ) (hQ : 0 < Q) (hz : z ∈ Ioo (0 : ℝ) 1)
    {X0 X1 X2 Y0 Y1 Y2 : ℂ → ℂ} (h0 : Differentiable ℂ X0) (h1 : Differentiable ℂ X1) (h2 : Differentiable ℂ X2)
    (g0 : Differentiable ℂ Y0) (g1 : Differentiable ℂ Y1) (g2 : Differentiable ℂ Y2) :
    Mild fun ε => realNorm e μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * X0 ε + photonB i Q z ε * Y0 ε)
        (photonA i z ε * X1 ε + photonB i Q z ε * Y1 ε)
        (photonA i z ε * X2 ε + photonB i Q z ε * Y2 ε) / (i.weight z : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ((PartonicR.shat (Q ^ 2) z : ℝ) : ℂ) ≠ 0 := by
    have : 0 < PartonicR.shat (Q ^ 2) z := by
      unfold PartonicR.shat
      exact div_pos (mul_pos (pow_pos hQ 2) (sub_pos.2 hz.2)) hz.1
    exact_mod_cast this.ne'
  have hB : Differentiable ℂ (splitB i) := by
    cases i
    · exact differentiable_const (4 : ℂ)
    · exact (by fun_prop : Differentiable ℂ fun ε : ℂ => 8 * (3 - 2 * ε))
  have c : ∀ {X Y : ℂ → ℂ}, Differentiable ℂ X → Differentiable ℂ Y →
      Mild fun ε => photonA i z ε * X ε + photonB i Q z ε * Y ε := by
    intro X Y hX hY
    refine (mild_inv_two.mul (.of_diff (g := fun ε => splitA i * (i.weight z : ℂ) * X ε +
      splitB i ε * (i.weight z : ℂ) * z ^ 2 / (Q : ℂ) ^ 2 * Y ε) (by fun_prop))).congr fun ε _ _ => ?_
    simp only [photonA_eq, photonB_eq, div_eq_mul_inv, mul_inv]
    ring
  have G : ∀ {a b : ℂ → ℂ}, Mild a → Differentiable ℂ b →
      Mild fun ε => a ε * Gamma (1 - ε) / Gamma (b ε) := fun ha hb => by
    simp only [div_eq_mul_inv]
    exact (ha.mul (mild_Gamma (by simp))).mul (mild_inv_Gamma hb)
  have hN : Mild fun ε => realNorm e μ ε := by
    refine ((((mild_cpow (c := (μ : ℂ)) (by exact_mod_cast hμ.ne') (g := fun ε => ((2 : ℕ) : ℂ) * ε)
      (by fun_prop)).mul (mild_cpow (c := (2 * Real.pi : ℂ)) (mul_ne_zero two_ne_zero hpi)
        (g := fun ε => -(4 - 2 * ε)) (by fun_prop))).mul (.of_diff (differentiable_const (2 * (Real.pi : ℂ) ^ 2)))).mul
        (.of_diff (differentiable_const (realPre e)))).congr fun ε _ _ => ?_
    simp only [realNorm, FR.couplingFactor, hardMeasure, cpow_neg]
  have hY := ((((mild_cpow hpi (g := fun ε => 1 - ε) (by fun_prop)).mul
    (mild_inv_Gamma (g := fun ε => 1 - ε) (by fun_prop))).mul
      (mild_cpow hs (g := fun ε => -ε) (by fun_prop))).mul
      ((((c h0 g0).mul (G mild_Gamma_neg (b := fun ε => 1 - 2 * ε) (by fun_prop))).add
        ((c h1 g1).mul (G (mild_Gamma (a := 1) (by simp)) (b := fun ε => 2 - 2 * ε) (by fun_prop)))).add
        ((c h2 g2).mul (G (mild_Gamma (a := 2) (by norm_num)) (b := fun ε => 3 - 2 * ε) (by fun_prop)))))
  refine ((hN.mul hY).mul (.of_diff (differentiable_const ((i.weight z : ℂ)⁻¹)))).congr fun ε _ _ => ?_
  simp only [yInt, div_eq_mul_inv]

/-- **[P4.h13.reg.d15]** The common form of the profiles [P4.h13.v3] with entire coefficients. -/
theorem mild_profile (e : ℝ) {μ Q z : ℝ} (hμ : 0 < μ) (hQ : 0 < Q) (hz : z ∈ Ioo (0 : ℝ) 1)
    {X0 X1 X2 Y0 Y1 Y2 : ℂ → ℂ} (h0 : Differentiable ℂ X0) (h1 : Differentiable ℂ X1) (h2 : Differentiable ℂ X2)
    (g0 : Differentiable ℂ Y0) (g1 : Differentiable ℂ Y1) (g2 : Differentiable ℂ Y2) :
    Mild fun ε => realNorm e μ ε * yInt (Q ^ 2) z ε
        (2 * z / (2 - 2 * ε) * X0 ε + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y0 ε)
        (2 * z / (2 - 2 * ε) * X1 ε + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y1 ε)
        (2 * z / (2 - 2 * ε) * X2 ε + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * Y2 ε) / z :=
  mild_profile_all .F2 e hμ hQ hz h0 h1 h2 g0 g1 g2

/-- **[P4.h13.reg.d16.all] The four real-emission values are kernel families**, `F₁` and `F₂`, for `0 < ‖ε‖ < 1`. -/
theorem polyFamily_real_all (i : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q μ : ℝ} (hQ : 0 < Q)
    (hμ : 0 < μ) :
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (ladderG f) i Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) i Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (outerRightG f) i Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (struckG f) i Q μ ε) 1 := by
  have mk : ∀ {K : ℂ → CoeffFn}, (∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → IsPoly ε (K ε).plus) →
      (∀ ε : ℂ, (K ε).delta = DR.endpointRegAny (K ε).plus 1 ∧ (K ε).reg = 0) →
      (∀ z ∈ Ioo (0 : ℝ) 1, Mild fun ε => (K ε).plus z) → PolyFamily K 1 := fun hp hd hm =>
    ⟨hp, fun ε _ _ => (hd ε).1, fun ε _ _ => (hd ε).2, fun z hz => (hm z hz).2, fun z hz => (hm z hz).1⟩
  refine ⟨mk (fun ε h0 h1 => (isPoly_real_all th ct f μ hQ h0 h1 i).1) (fun ε => ?_) (fun z hz => ?_),
    mk (fun ε h0 h1 => (isPoly_real_all th ct f μ hQ h0 h1 i).2.1) (fun ε => ?_) (fun z hz => ?_),
    mk (fun ε h0 h1 => (isPoly_real_all th ct f μ hQ h0 h1 i).2.2.1) (fun ε => ?_) (fun z hz => ?_),
    mk (fun ε h0 h1 => (isPoly_real_all th ct f μ hQ h0 h1 i).2.2.2) (fun ε => ?_) (fun z hz => ?_)⟩
  · exact disOneLoop_two_parts_all i th ct f (data_ladder f).route (data_ladder f).ins (data_ladder f).cut
      (data_ladder f).dis (legs_real f (data_ladder f).s0 (data_ladder f).s1) μ hQ ε
  · exact (mild_profile_all i (th.charge f) hμ hQ hz (X0 := fun ε => 8 * (ε - 1) ^ 2 * (1 - z)) (X1 := fun _ => 0)
      (X2 := fun _ => 0) (Y0 := fun _ => 0) (Y1 := fun ε => 4 * (1 - ε) * Q ^ 2 / z)
      (Y2 := fun ε => -(4 * (1 - ε) * Q ^ 2 / z)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).congr fun ε h0 h1 => disOneLoop_ladder_all th ct f hQ hz.1 hz.2 h0 h1 i
  · exact disOneLoop_two_parts_all i th ct f (data_outerLeft f).route (data_outerLeft f).ins (data_outerLeft f).cut
      (data_outerLeft f).dis (legs_real f (data_outerLeft f).s0 (data_outerLeft f).s1) μ hQ ε
  · exact (mild_profile_all i (th.charge f) hμ hQ hz (X0 := fun ε => 8 * (ε - 1) * z / (z - 1))
      (X1 := fun ε => -8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) (X2 := fun _ => 0) (Y0 := fun _ => 0)
      (Y1 := fun _ => 0) (Y2 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).congr fun ε h0 h1 => disOneLoop_outerLeft_all th ct f hQ hz.1 hz.2 h0 h1 i
  · exact disOneLoop_two_parts_all i th ct f (data_outerRight f).route (data_outerRight f).ins (data_outerRight f).cut
      (data_outerRight f).dis (legs_real f (data_outerRight f).s0 (data_outerRight f).s1) μ hQ ε
  · exact (mild_profile_all i (th.charge f) hμ hQ hz (X0 := fun ε => 8 * (ε - 1) * z / (z - 1))
      (X1 := fun ε => -8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) (X2 := fun _ => 0) (Y0 := fun _ => 0)
      (Y1 := fun _ => 0) (Y2 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).congr fun ε h0 h1 => disOneLoop_outerRight_all th ct f hQ hz.1 hz.2 h0 h1 i
  · exact disOneLoop_two_parts_all i th ct f (data_struck f).route (data_struck f).ins (data_struck f).cut
      (data_struck f).dis (legs_real f (data_struck f).s0 (data_struck f).s1) μ hQ ε
  · exact (mild_profile_all i (th.charge f) hμ hQ hz (X0 := fun _ => 0) (X1 := fun _ => 0)
      (X2 := fun ε => -8 * (ε - 1) ^ 2 / (z - 1)) (Y0 := fun _ => 0) (Y1 := fun _ => 0) (Y2 := fun _ => 0)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).congr fun ε h0 h1 => disOneLoop_struck_all th ct f hQ hz.1 hz.2 h0 h1 i

/-- **[P4.h13.reg.d16] The four real-emission values are kernel families** for `0 < ‖ε‖ < 1`. -/
theorem polyFamily_real (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q μ : ℝ} (hQ : 0 < Q)
    (hμ : 0 < μ) :
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F2 Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F2 Q μ ε) 1 ∧
    PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) (struckG f) .F2 Q μ ε) 1 :=
  polyFamily_real_all .F2 th ct f hQ hμ

/-- **[P4.h13.reg.d16a] The summed real-emission kernel** `realC2Coeff` [G.37.R14] is a kernel family. -/
theorem polyFamily_realC2Coeff {μ Q2 : ℝ} (hμ : 0 < μ) (hQ : 0 < Q2) :
    PolyFamily (fun ε => PartonicR.realC2Coeff μ Q2 ε) 1 := by
  have hpi : (4 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have G : ∀ {a b : ℂ → ℂ}, Mild a → Differentiable ℂ b →
      Mild fun ε => Gamma (1 - ε) * a ε / Gamma (b ε) := fun ha hb => by
    simp only [div_eq_mul_inv]
    exact ((mild_Gamma (by simp)).mul ha).mul (mild_inv_Gamma hb)
  have b1 : Mild PartonicR.realB1 := G mild_Gamma_neg (b := fun ε => 1 - 2 * ε) (by fun_prop)
  have b2 : Mild PartonicR.realB2 := G (mild_Gamma (a := 1) (by simp)) (b := fun ε => 2 - 2 * ε) (by fun_prop)
  have b3 : Mild PartonicR.realB3 :=
    (G (mild_Gamma (a := 2) (by norm_num)) (b := fun ε => 3 - 2 * ε) (by fun_prop)).congr fun ε _ _ => by
      rw [PartonicR.realB3, mul_comm (Gamma (2 - ε))]
  have hpref : Mild fun ε => PartonicR.realPref μ Q2 ε := by
    refine ((((Mild.of_diff (differentiable_const (FR.CF : ℂ))).mul
      ((mild_cpow hpi (g := fun ε => ε) (by fun_prop)).mul
        (mild_inv_Gamma (g := fun ε => 1 - ε) (by fun_prop)))).mul
      (mild_cpow (c := (μ : ℂ)) (by exact_mod_cast hμ.ne') (g := fun ε => 2 * ε) (by fun_prop))).mul
      (mild_cpow (c := (Q2 : ℂ)) (by exact_mod_cast hQ.ne') (g := fun ε => -ε) (by fun_prop))).mul
      mild_inv_two |>.congr fun ε _ _ => ?_
    simp only [PartonicR.realPref, msbarFactor, FR.transverseDim, div_eq_mul_inv]
  have hcoef : ∀ j : Fin 3, Mild fun ε => PartonicR.realCoef ε j := by
    intro j
    have p : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → Mild g := fun h => .of_diff h
    fin_cases j
    · refine (((p (g := fun ε => 4 * (ε - 1) ^ 2) (by fun_prop)).mul b1).add
        (((p (g := fun ε => -(4 * (ε ^ 2 - 1))) (by fun_prop)).mul b2).add
          ((p (g := fun ε => -(4 * (ε - 1) ^ 2)) (by fun_prop)).mul b3))).congr fun ε _ _ => ?_
      simp only [PartonicR.realCoef]
      ring
    · refine (((p (g := fun ε => -8 * ε * (ε - 1)) (by fun_prop)).mul b1).add
        (((p (g := fun ε => 8 * (ε ^ 2 - 1)) (by fun_prop)).mul b2).add
          ((p (g := fun ε => -(8 * (3 - 2 * ε) * (ε - 1))) (by fun_prop)).mul b3))).congr fun ε _ _ => ?_
      simp only [PartonicR.realCoef]
      ring
    · refine (((p (g := fun ε => 4 * (ε - 1) ^ 2) (by fun_prop)).mul b1).add
        ((p (g := fun ε => 8 * (3 - 2 * ε) * (ε - 1)) (by fun_prop)).mul b3)).congr fun ε _ _ => ?_
      simp only [PartonicR.realCoef]
  have hprof : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ p : ℂ, Mild fun ε => prof p ε z := fun z hz p => by
    obtain ⟨z0, z1, -⟩ := ne_of_Ioo hz
    exact (mild_cpow z0 (g := fun ε => DR.affExp p 1 ε - 1) (by unfold DR.affExp; fun_prop)).mul
      (mild_cpow z1 (g := fun ε => DR.affExp 0 (-1) ε - 1) (by unfold DR.affExp; fun_prop))
  have hm : ∀ z ∈ Ioo (0 : ℝ) 1, Mild fun ε => PartonicR.realC2 μ Q2 ε z := fun z hz =>
    (hpref.mul (((hcoef 0).mul (hprof z hz 1)).add (((hcoef 1).mul (hprof z hz 2)).add
      ((hcoef 2).mul (hprof z hz 3))))).congr fun ε h0 h1 => PartonicR.realC2_eq hQ h0 h1 hz
  refine ⟨fun ε h0 h1 => ⟨PartonicR.realPref μ Q2 ε * PartonicR.realCoef ε 0,
    PartonicR.realPref μ Q2 ε * PartonicR.realCoef ε 1, PartonicR.realPref μ Q2 ε * PartonicR.realCoef ε 2,
    fun z hz => (PartonicR.realC2_eq hQ h0 h1 hz).trans (by ring)⟩, fun ε _ _ => rfl, fun ε _ _ => rfl,
    fun z hz => (hm z hz).2, fun z hz => (hm z hz).1⟩

/-- **[P4.h13.reg.d17] The form for the region terms of the real cuts.** One radius `r > 0` serves all quark flavours
and `x`. If `v η ε` tends for `Re ε < 0` to `∫_x^1 dz/z K_ε(z) f⁰(x/z)`, with `K` a kernel family, its continued limit
is the convolution of `K_ε` with the bare tree PDF for `0 < ‖ε‖ < r`. -/
theorem exists_limCont_treePdf {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : Fin th.nf) (anti : Bool) (μr x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      ∀ K : ℂ → CoeffFn, PolyFamily K 1 → ∀ v : ℝ → ℂ → ℂ,
      let f0 : ℂ → ℝ → ℂ := ren.pdfBare T 0 (if anti then .antiquark f else .quark f) μr
      (∀ ε : ℂ, ‖ε‖ < r → ε.re < 0 → Tendsto (fun η => v η ε) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ z in x..1, (K ε).plus z * (f0 ε (x / z) / z)))) →
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → DR.limCont v ε = conv (K ε) (f0 ε) x := by
  obtain ⟨α, hα, hα1, H⟩ := exists_treePdf_holderAt' T hT
  refine ⟨α, hα, ?_⟩
  intro f anti μr x hx K hK v f0 hv ε h0 h1
  have hK' : PolyFamily K α := ⟨fun ε h0 h1 => hK.poly ε h0 (h1.trans_le hα1),
    fun ε h0 h1 => hK.delta ε h0 (h1.trans_le hα1), fun ε h0 h1 => hK.reg ε h0 (h1.trans_le hα1),
    fun z hz ε h0 h1 => hK.holo z hz ε h0 (h1.trans_le hα1), hK.mero⟩
  cases anti
  · obtain ⟨⟨F, L, h⟩, -⟩ := H f x hx
    have e : ∀ ε, f0 ε = collinsTreePdf T (T.treeQuarkDensity f) := fun ε =>
      funext fun ξ => (pdfBare_zero_eq_collins ren T f μr ξ ε).1
    simp only [e] at hv ⊢
    exact (h.isLimCont_conv hK' hα le_rfl hv).2 ε h0 h1
  · obtain ⟨-, F, L, h⟩ := H f x hx
    have e : ∀ ε, f0 ε = collinsTreePdf T (T.treeAntiquarkDensity f) := fun ε =>
      funext fun ξ => (pdfBare_zero_eq_collins ren T f μr ξ ε).2
    simp only [e] at hv ⊢
    exact (h.isLimCont_conv hK' hα le_rfl hv).2 ε h0 h1

end DISFact.RegionLim
