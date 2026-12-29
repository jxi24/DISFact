import DISFact.Assembly.NonVacuityPdfCancel
import DISFact.Assembly.WilsonOnePdfMatch
import DISFact.Assembly.WilsonOnePdfReal
import DISFact.Assembly.WilsonOneVertexSum

/-!
# Chapter 8: the Wilson line graphs of the quark PDF of the witness

`NOTES/plan-nonvacuity.md`, task P, step P2. The values [P4.h12.a.w] and [P4.h12.a3.m.v] of the real and virtual graphs
with one gluon between the quark and the Wilson line, for the witness [P5.V.1.W4], as the integrals [P5.V.1.P3.d2] and
[P5.V.1.P3.d5], for `0 < ξ ≤ 1`. The virtual value of the library needs `ξ < 1`; at `ξ = 1` the density of the witness is
0, and the same proof applies.
-/

namespace DISFact.NonVacuityPdf

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal _root_.DISFact.WilsonOne CutGraph

variable {nf : ℕ} {X : ℝ}

/-- **[P5.V.1.P2.h10]** The density of the witness for `p > 0`. -/
theorem edge_density (f : Fin nf) {p : ℝ} (hp : 0 < p) (y : LF.Momentum) :
    (p ≤ 1 → (edgeQuarkTarget nf f).treeQuarkDensity f ⟨p, y.1, y.2⟩ = ((1 - p) ^ 2 : ℝ) * (wG y : ℂ)) ∧
      (1 ≤ p → (edgeQuarkTarget nf f).treeQuarkDensity f ⟨p, y.1, y.2⟩ = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [edgeQuarkTarget_density_eq nf f _ hp h, wG]
    push_cast; ring
  · have h0 : spacelikeCutoff (p - 1) = 0 := by
      unfold spacelikeCutoff
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [edgeQuarkTarget_density]
    simp [h0]

/-- **[P5.V.1.P2.d7]** The common factor of the order-two PDF graphs, without `Γ(ε)` and the coupling. -/
noncomputable def wN (ε : ℂ) : ℂ :=
  loopNorm ε * ((4 * Real.pi : ℂ) ^ 2 * (4 / 3) * (2 * Real.pi)) * (Real.pi : ℂ) ^ (1 - ε)

/-- **[P5.V.1.P2.d8]** Number of labellings of a class. -/
noncomputable def wL : ℂ := (Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)

/-- **[P5.V.1.P2.h11b]** The number of labellings is not 0. -/
theorem wL_ne : wL ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 5) (by exact_mod_cast Nat.factorial_ne_zero 12)

/-- **[P5.V.1.P2.h11]** The phase of an eikonal propagator at `i0 = 0`. -/
theorem eikonalProp_zero (b : Bool) (l : ℝ) : Model.SM.eikonalProp b l 0 = Chain.sideConj b I / l := by
  simp [Model.SM.eikonalProp]

/-- **[P5.V.1.P2.h11c]** The phases on the two sides of the cut are inverse. -/
theorem phase_mul (b : Bool) : Chain.sideConj b I * Chain.sideConj (!b) I = 1 := by
  cases b <;> simp [Chain.sideConj]

/-- **[P5.V.1.P2.h11d]** The same for the phase of the quark line. -/
theorem phase_sgI (b : Bool) : Chain.sideConj (!b) I * sgI b = 1 := by
  cases b <;> simp [Chain.sideConj, sgI]

/-- **[P5.V.1.P2.h11a]** The kinematic factor of the real graphs. -/
theorem wW_aux (hX : 0 < X) {p : ℝ} (hp : p ∈ Ioo X 1) :
    (2 * Real.pi : ℂ) * ((((1 - X / p : ℝ) : ℂ))⁻¹ * ((X / p ^ 2 : ℝ) : ℂ)) =
      ((Real.pi / (p - X) : ℝ) : ℂ) * (((p - X : ℝ) : ℂ))⁻¹ * (2 * X) * ((1 - X / p : ℝ) : ℂ) := by
  obtain ⟨h0, -, -, -, -, -, -, -, -, h9⟩ := z_facts hX hp
  have r : 2 * Real.pi * ((1 - X / p)⁻¹ * (X / p ^ 2)) = Real.pi / (p - X) * (p - X)⁻¹ * (2 * X) * (1 - X / p) := by
    have e : 1 - X / p = (p - X) / p := by field_simp
    rw [e]
    have := h9.ne'
    field_simp
  have h := congrArg (fun r : ℝ => (r : ℂ)) r
  simp only [ofReal_mul, ofReal_inv, ofReal_ofNat] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **[P5.V.1.P2.e] The real integrand at `i0 = 0`** for the witness. -/
theorem wilPhi_edge (f : Fin nf) (hX : 0 < X) (b : Bool) (ε : ℂ) (z : ℝ × LF.Momentum) :
    wilPhi b X 0 0 ε (densA false (edgeQuarkTarget nf f) f) z.1 z.2 =
      ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (-(2 * Real.pi) * Chain.sideConj (!b) I)) * realF X ε z := by
  unfold realF
  by_cases hp : z.1 ∈ Ioo X 1
  swap
  · rw [indicator_of_notMem hp, mul_zero]
    rcases le_or_gt z.1 X with h | h
    · exact (wil_of_le h).2.2 ε z.2
    · have h1 : 1 ≤ z.1 := not_lt.1 fun h' => hp ⟨h, h'⟩
      have h0 : densA false (edgeQuarkTarget nf f) f z.1 z.2 = 0 := (edge_density f (hX.trans h) z.2).2 h1
      simp [wilPhi, h0]
  rw [indicator_of_mem hp]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := z_facts hX hp
  have hd : densA false (edgeQuarkTarget nf f) f z.1 z.2 = ((1 - z.1) ^ 2 : ℝ) * (wG z.2 : ℂ) :=
    (edge_density f h0 z.2).1 hp.2.le
  by_cases hG : wG z.2 = 0
  · simp [wilPhi, hd, hG, wP]
  have hV : 0 < wV X (X / z.1) z.2 := by
    have hk := wG_neg hG
    have := mul_nonneg h1.le (sq_nonneg ‖z.2.2‖)
    unfold wV; nlinarith
  have hm : ladMass X 0 (sgR b) z.1 z.2 = ((1 - X / z.1 : ℝ) : ℂ) * ((wV X (X / z.1) z.2 : ℝ) : ℂ) := by
    unfold ladMass wV; push_cast; ring
  have hz : ((1 - X / z.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  have hc : LF.cutFactor (z.1 - X) = Real.pi / (z.1 - X) := ite_eq_left h9
  unfold wilPhi wilWt
  rw [hd, hm, mul_cpow_ofReal_nonneg h4.le hV.le, eikonalProp_zero, hc]
  unfold wW wP
  rw [show (-1 - ε : ℂ) = -1 + -ε from sub_eq_add_neg _ _, cpow_add _ _ hz, cpow_neg_one]
  linear_combination ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * Chain.sideConj (!b) I * ((1 - X / z.1 : ℝ) : ℂ) ^ (-ε) *
    ((1 - z.1) ^ 2 : ℝ) * (wG z.2 : ℂ) * ((wV X (X / z.1) z.2 : ℝ) : ℂ) ^ (-ε)) * wW_aux hX hp

/-- **[P5.V.1.P2.f] The virtual integrand at `i0 = 0`** for the witness. -/
theorem virInt_edge (f : Fin nf) (hX : 0 < X) (hX1 : X ≤ 1) (b : Bool) (ε : ℂ) (z : ℝ × LF.Momentum) :
    virInt b X 0 0 ε (legDens (flowDensity true (edgeQuarkTarget nf f) f) X) z =
      ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (2 * Real.pi)) * virF X ε z := by
  unfold virInt virF
  by_cases hy : z.1 ∈ Ioo (0 : ℝ) 1
  swap
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, mul_zero]
  rw [indicator_of_mem hy, indicator_of_mem hy]
  have hd : legDens (flowDensity true (edgeQuarkTarget nf f) f) X z.2 = ((1 - X) ^ 2 : ℝ) * (wG z.2 : ℂ) :=
    (edge_density f hX z.2).1 hX1
  by_cases hG : wG z.2 = 0
  · simp [virPhi, hd, hG, wP]
  have hV : 0 < wV X 1 z.2 := by
    have hk := wG_neg hG
    have := sq_nonneg ‖z.2.2‖
    unfold wV; nlinarith
  have h1 : 0 < 1 - z.1 := by linarith [hy.2]
  have hm : virMass X 0 (sgR b) z.1 z.2 = ((z.1 * (1 - z.1) : ℝ) : ℂ) * ((wV X 1 z.2 : ℝ) : ℂ) := by
    unfold virMass wV; push_cast; ring
  have hz : (z.1 : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
  have hz1 : ((1 - z.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold virPhi virWt
  rw [hd, hm, mul_cpow_ofReal_nonneg (mul_pos hy.1 h1).le hV.le, ofReal_mul z.1, mul_cpow_ofReal_nonneg hy.1.le h1.le,
    eikonalProp_zero]
  unfold wP
  rw [show (1 - (z.1 : ℂ)) = ((1 - z.1 : ℝ) : ℂ) by push_cast; ring, show (1 - ε : ℂ) = -ε + 1 by ring, cpow_add (-ε) 1 hz1,
    cpow_one, show (-ε - 1 : ℂ) = -ε + -1 by ring, cpow_add _ _ hz, cpow_neg_one]
  have hp := phase_sgI b
  push_cast at *
  field_simp
  linear_combination (Gamma ε * (1 - (X : ℂ)) ^ 2 * (wG z.2 : ℂ) * (z.1 : ℂ) ^ (-ε) * (1 - (z.1 : ℂ)) ^ (-ε) *
    ((wV X 1 z.2 : ℝ) : ℂ) ^ (-ε)) * hp

/-! ### Values -/

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

/-- **[P5.V.1.P2.h12]** A class whose labellings all have the value `v`. -/
theorem classSum_const (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ)
    (ε v : ℂ) (h : ∀ Γ' ∈ CtGraphs.labellings Γ, pdfGraphValue th radialDimReg ct T a Γ' ξ μ ε = v)
    (hc : (CtGraphs.labellings Γ).card = Nat.factorial 5 * Nat.factorial 12) : PdfTwo.classSum ct T a Γ ξ μ ε = wL * v := by
  unfold PdfTwo.classSum
  rw [Finset.sum_congr rfl h, Finset.sum_const, hc, nsmul_eq_mul, wL]
  push_cast; ring

/-- **[P5.V.1.P2.g] The real Wilson classes.** If a function `G`, meromorphic at 0, equals `N Γ(ε) ∫ realF` for `Re ε < 0`,
the class has the value `μ^{2ε} G` near `ε = 0`. -/
theorem real_class (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (f : Fin th.nf) (hX : 0 < X) (μ : ℝ) (b : Bool)
    {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, G ε = wN ε * Gamma ε * ∫ y, realF X ε y) :
    (fun ε => edgeClass ct f X μ ε (.mixed b (!b))) =ᶠ[𝓝[≠] 0] fun ε => FR.couplingFactor μ ε 2 * G ε := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨hA, hs⟩ := ladderAmp_densA hT false f hX
  have hlim : limCont (wilU b X (densA false (edgeQuarkTarget th.nf f) f) (wilConst b)) =ᶠ[𝓝[≠] 0] fun ε => wL⁻¹ * G ε := by
    refine limCont_eventuallyEq ((analyticAt_const.meromorphicAt).mul hG) ?_
    filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 hre hb
    have h2 := (tendsto_integral_wilPhi b 1 hX hA hs hre (mem_ball_zero_iff.1 hb)).const_mul (wilConst b ε)
    simp only [one_mul] at h2
    have e : wilConst b ε * ∫ z : ℝ × LF.Momentum, wilPhi b X 0 0 ε (densA false (edgeQuarkTarget th.nf f) f) z.1 z.2 =
        wL⁻¹ * G ε := by
      simp only [wilPhi_edge f hX b ε]
      rw [integral_const_mul, h1]
      have hp := phase_mul b
      unfold wilConst wN wL
      linear_combination (loopNorm ε * (1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))) * ((4 * Real.pi : ℂ) ^ 2 * (4 / 3)) *
        ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (2 * Real.pi)) * ∫ y, realF X ε y) * hp
    rw [e] at h2
    exact h2
  filter_upwards [hlim, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 hb
  have hP : X * (edgeQuarkTarget th.nf f).Pplus = X := mul_one X
  refine (classSum_const ct _ _ _ X μ ε (FR.couplingFactor μ ε 2 * (wL⁻¹ * G ε)) (fun Γ hΓ => ?_)
    (PdfTwo.PdfTwoShape.card_labellings f false (.mixed b (!b)))).trans ?_
  · obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    have := pdfGraphValue_rG ct hg (edgeQuarkTarget th.nf f) hT false f b σV σH hX μ (mem_ball_zero_iff.1 hb)
    rw [hP, h1] at this
    exact this
  · field_simp [wL_ne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.P2.h13]** The value [P4.h12.a3.v] of a virtual graph with the hypotheses on the density at `ξP⁺` instead of `ξ < 1`. -/
theorem pdfGraphValue_vG_of_legAmp {f : Fin th.nf} {a s : Bool} (ct : CounterTerms th.nf)
    (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hF : PreForm a f s)
    (σV : Equiv.Perm (Fin (vG a f s).g.nV)) (σH : Equiv.Perm (Fin (vG a f s).g.nH)) {ξ : ℝ} (hξ : 0 < ξ) (μ : ℝ)
    (hB : LegAmp (legDens (flowDensity (!a) T f) (ξ * T.Pplus)))
    (hs : ∀ k, legDens (flowDensity (!a) T f) (ξ * T.Pplus) k ≠ 0 → 2 * (ξ * T.Pplus) * k.1 ≤ ‖k.2‖ ^ 2)
    {ε : ℂ} (hε : ‖ε‖ < 1) :
    pdfGraphValue th radialDimReg ct T (ladderParton f a) ((vG a f s).relabel σV σH) ξ μ ε = virValue s a T f ξ μ ε := by
  have htr : ∀ K : Kin th.nf, K.pdf = some (ladderParton f a, ξ) → K.gaugeParam = 1 → Transports K (vG a f s) σV σH :=
    fun K hK hgp R' H _ η d => xG_pre_unrelabel K hK hgp R' H η d
  have hP : (vG a f s).IsPDF (ladderParton f a) := PdfTwo.mixG_isPDF f a s s
  have hPR := CutGraph.IsPDF.relabel hP σV σH
  have hw0 : Canon.cutWilson (vG a f s) (vl s) = true := by cases s <;> cases a <;> rfl
  obtain ⟨R', hR, ⟨w, hj⟩, hq⟩ := routing_pdf_cutWilson hPR (σH (vl s))
    ((Canon.cutWilson_relabel ..).trans hw0)
    ((side_vtx_relabel (Γ := vG a f s) (σV := σV) (σH := σH) (vl s)).trans (by cases s <;> rfl))
  have hj' : R'.unrelabel.coord w = vl s := (congrArg σH.symm hj).trans (σH.symm_apply_apply _)
  obtain ⟨u, b, e, h⟩ := exists_vRoute hj' fun x => hq (σH x)
  set K := pdfKin th ct T (ladderParton f a) ξ μ with hKd
  have hK : K.pdf = some (ladderParton f a, ξ) := rfl
  have hX : 0 < ξ * T.Pplus := mul_pos hξ T.Pplus_pos
  refine (pdfGraphValue_of_one radialDimReg ct T (ladderParton f a) hPR hR ((hardShape_unrelabel R').trans h.hardShape)
    (fun k => (onShellInsertion_unrelabel k R').trans (VRoute.onShell k)) ξ μ ε).trans ?_
  rw [ctCoeff_relabel (vG a f s) σV σH (Term.base K R') (Term.base K R'.unrelabel) rfl, couplingFactor_relabel]
  have c1 : ctCoeff (Term.base K R'.unrelabel) ε = 1 := by
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    cases a <;> fin_cases v <;> rfl
  have c2 : FR.couplingFactor μ ε ((vG a f s).g.gPower - 2 * ctOrderSum (Γ := vG a f s)) = FR.couplingFactor μ ε 2 := rfl
  rw [c1, c2, one_mul]
  unfold virValue
  refine congrArg _ ((limCont_vir s hX hB (κ := 1) one_pos hs (w₀ := 1) (C := virConst) (fun ε' hre hε' η hη _ => ?_) hε).trans
    (one_mul _))
  refine (integral_outer_pinned (Term.base K R') (w := w) (u := u) h.ne h.all
    ((congrFun (pinPlus_unrelabel K R') w).trans (h.pin K hK).1) _).trans ?_
  refine Eq.trans (integral_congr_ae (.of_forall fun kT => hardValueOne_vG K hK hg hF (htr K hK hg) R' h hX hB _ rfl hη hre hε')) ?_
  rw [integral_const_mul, integral_endpoint_virPhi hX hη (hB.const_mul _) one_pos hre hε', ← integral_const_mul, one_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hXC : ((ξ * T.Pplus : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold virInt virConst
  dsimp only
  by_cases hz : z.1 ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hz]
    unfold virPhi
    field_simp
  · simp only [indicator_of_notMem hz, mul_zero]

/-- **[P5.V.1.P2.h14]** The density of the witness at fixed `k⁺ = X ≤ 1` is a weight, and vanishes at timelike momentum. -/
theorem legAmp_edge (f : Fin nf) (hX : 0 < X) (hX1 : X ≤ 1) :
    LegAmp (legDens (flowDensity true (edgeQuarkTarget nf f) f) X) ∧
      ∀ k, legDens (flowDensity true (edgeQuarkTarget nf f) f) X k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2 := by
  rcases hX1.lt_or_eq with h | h
  · exact legAmp_flow (edgeQuarkTarget_collinearScaling nf f) true f hX h
  have h0 : legDens (flowDensity true (edgeQuarkTarget nf f) f) X = fun _ => 0 :=
    funext fun k => (edge_density f hX k).2 h.ge
  rw [h0]
  exact ⟨⟨continuous_const, fun N => ⟨0, le_rfl, fun k => by simp⟩⟩, fun k hk => absurd rfl hk⟩

/-- **[P5.V.1.P2.i] The virtual Wilson classes**, `0 < ξ ≤ 1`. -/
theorem vir_class (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (f : Fin th.nf) (hX : 0 < X) (hX1 : X ≤ 1) (μ : ℝ)
    (s : Bool) {G : ℂ → ℂ} (hG : MeromorphicAt G 0)
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] 0, G ε = -(wN ε * Gamma ε * ∫ y, virF X ε y)) :
    (fun ε => edgeClass ct f X μ ε (.mixed s s)) =ᶠ[𝓝[≠] 0] fun ε => FR.couplingFactor μ ε 2 * G ε := by
  obtain ⟨hB, hs⟩ := legAmp_edge f hX hX1
  have hlim : limCont (virU s X (legDens (flowDensity true (edgeQuarkTarget th.nf f) f) X) virConst) =ᶠ[𝓝[≠] 0]
      fun ε => wL⁻¹ * G ε := by
    refine limCont_eventuallyEq ((analyticAt_const.meromorphicAt).mul hG) ?_
    filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 hre hb
    have h2 := (tendsto_integral_virInt s hX hB one_pos hs hre (mem_ball_zero_iff.1 hb)).const_mul (virConst ε)
    simp only [one_mul] at h2
    have e : virConst ε * ∫ z, virInt s X 0 0 ε (legDens (flowDensity true (edgeQuarkTarget th.nf f) f) X) z =
        wL⁻¹ * G ε := by
      simp only [virInt_edge f hX hX1 s ε]
      rw [integral_const_mul, h1]
      unfold virConst virFac wN wL
      ring
    rw [e] at h2
    exact h2
  filter_upwards [hlim, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h1 hb
  have hP : X * (edgeQuarkTarget th.nf f).Pplus = X := mul_one X
  refine (classSum_const ct _ _ _ X μ ε (FR.couplingFactor μ ε 2 * (wL⁻¹ * G ε)) (fun Γ hΓ => ?_)
    (PdfTwo.PdfTwoShape.card_labellings f false (.mixed s s))).trans ?_
  · obtain ⟨σV, σH, rfl⟩ := OrderTwo.exists_relabel_of_mem hΓ
    have := pdfGraphValue_vG_of_legAmp (a := false) (s := s) ct hg (edgeQuarkTarget th.nf f) (preForm_quark f s) σV σH hX μ
      (by rw [hP]; exact hB) (by rw [hP]; exact hs) (mem_ball_zero_iff.1 hb)
    refine this.trans ?_
    unfold virValue
    rw [hP]
    exact congrArg _ h1
  · field_simp [wL_ne]

end DISFact.NonVacuityPdf
