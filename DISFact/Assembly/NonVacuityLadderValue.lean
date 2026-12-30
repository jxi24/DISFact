import DISFact.Assembly.NonVacuityLadderDom
import DISFact.Assembly.NonVacuityLadderFamily

/-!
# [P5.V.1.L2] The exact ladder cut near `ε = 0` and the limit of the ladder remainder

`ladder_exact_tendsto`: for the witness the exact ladder cut has the finite limit [P5.V.1.L2.d4] at `ε = 0`, at every `Q > 0`.
With the region terms [P5.V.1.L4.c] and the cut sum [P5.V.1.L4.d] this gives the limit of the remainder of every ladder graph.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.DR NonVacuityPdf

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.L2.c1]** The value of the hard loop of the exact ladder cut at fixed target leg, `η > 0`, `-1/4 ≤ Re ε < 0`. -/
theorem ladder_hardValueOne {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg hr : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {f : Fin nf}
    {Pp Pm x qm : ℝ} (F : CutForm t k j hq hg a s (-x) qm (ladPre K f)) (hT : K.T = edgeQuarkTarget nf f)
    (hP : K.projectorP = ⟨Pp, Pm, 0⟩) (hx : 0 < x) (hqm : 0 < qm) (r1 : t.route.loopCoeff hr k = a)
    (r2 : t.route.loopCoeff hr j = -s) (r3 : t.route.qCoeff hr = -t.route.qCoeff hg)
    (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε.re < 0) (hε' : |ε.re| ≤ 1 / 4) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      ladNorm (K.charge f) ε * if 0 < ((a : ℝ) • z ⟨k, F.ne⟩).1 - x then
        (((((a : ℝ) • z ⟨k, F.ne⟩).1 - x)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
          ladIn (edgeDens nf f) ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε))
            ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2) Pp Pm x qm η ε ((a : ℝ) • z ⟨k, F.ne⟩) y else 0 := by
  set α := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) with hα
  set β := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 with hβ
  set p : LF.Momentum := (a : ℝ) • z ⟨k, F.ne⟩ with hp
  have hXp : a * (z ⟨k, F.ne⟩).1 + -x = p.1 - x := by rw [hp]; simp [sub_eq_add_neg]
  let g : ℝ → ℂ := fun y => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ladIn (edgeDens nf f) α β Pp Pm x qm η ε p y
  let G : ℝ → ℂ := fun lp => ladNorm (K.charge f) ε / ((p.1 - x : ℝ) : ℂ) ^ 2 * g (lp / (p.1 - x))
  by_cases hX : 0 < p.1 - x
  swap
  · rw [ite_eq_right hX, mul_zero, F.hardValueOne_eq z (neg_lt_zero.2 hx) r1 r2 r3 (G := fun _ => 0) (C := 0) ?_ ?_ ?_,
      hXp, ite_eq_right hX]
    · intro l0 hl; rw [hXp] at hl; exact absurd (hl.1.trans hl.2) hX
    · exact continuousOn_const
    · simp
  obtain ⟨c1, C, c2⟩ := ladIn_cont (α := α) (β := β) (Pp := Pp) (Pm := Pm) (struckDens_edge nf f) (by norm_num) hx hqm hη hε' hX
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
  rw [F.hardValueOne_eq z (neg_lt_zero.2 hx) r1 r2 r3 (G := G) (C := ‖ladNorm (K.charge f) ε / ((p.1 - x : ℝ) : ℂ) ^ 2‖ * (1 * C))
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
    exact ladder_hardPlus F hT hP z hη hε (X := p.1 - x) hXp.symm rfl hl.1 (hl.2.trans_eq hXp)
  · rw [hXp]
    exact continuousOn_const.mul (hgc.comp (by fun_prop) hy)
  · rw [hXp]
    intro lp h
    simp only [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hgb _ (hy lp h)) (norm_nonneg _)

/-! ### The coefficients at `ε = 0` -/

/-- **[P5.V.1.L2.c2]** The constant of the cut is analytic at `ε = 0`. -/
theorem analyticAt_ladNorm (e : ℝ) : AnalyticAt ℂ (ladNorm e) 0 := by
  have h2 : (2 * Real.pi : ℂ) ∈ slitPlane := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have h1 : AnalyticAt ℂ RegionReal.loopNorm 0 := by
    unfold RegionReal.loopNorm
    exact analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) h2)
  have h3 : AnalyticAt ℂ (struckC e) 0 := by unfold struckC; fun_prop
  have h4 : AnalyticAt ℂ (fun ε : ℂ => sphereArea (1 - 2 * ε)) 0 :=
    AnalyticAt.comp_of_eq (analyticAt_sphereArea (1 - 2 * 0)) (f := fun ε : ℂ => 1 - 2 * ε) (by fun_prop) rfl
  exact ((h1.mul h3).mul analyticAt_const).mul h4

/-- **[P5.V.1.L2.c3]** The two photon coefficients are analytic at `ε = 0`. -/
theorem analyticAt_photonSplit (P q : LC) (Q : ℝ) (i : StructFn) :
    AnalyticAt ℂ (fun ε : ℂ => (photonSplit (4 - 2 * ε) P q Q i).1) 0 ∧
      AnalyticAt ℂ (fun ε : ℂ => (photonSplit (4 - 2 * ε) P q Q i).2) 0 := by
  have hd : AnalyticAt ℂ (fun ε : ℂ => (4 - 2 * ε - 2)⁻¹) 0 := AnalyticAt.fun_inv (by fun_prop) (by norm_num)
  have hd1 : AnalyticAt ℂ (fun ε : ℂ => 4 - 2 * ε - 1) 0 := by fun_prop
  have k0 : AnalyticAt ℂ (fun ε : ℂ => 1 / (4 - 2 * ε - 2)) 0 := by simpa only [one_div] using hd
  have k1 : ∀ a b : ℂ, AnalyticAt ℂ (fun ε : ℂ => a / ((4 - 2 * ε - 2) * b)) 0 := fun a b =>
    ((analyticAt_const (v := a / b)).mul hd).congr (Eventually.of_forall fun ε => by
      simp only [Pi.mul_apply]
      rw [mul_comm (4 - 2 * ε - 2 : ℂ) b, ← div_div, div_eq_mul_inv (a / b)])
  have k2 : ∀ a b : ℂ, AnalyticAt ℂ (fun ε : ℂ => a * (4 - 2 * ε - 1) / ((4 - 2 * ε - 2) * b)) 0 := fun a b =>
    (((analyticAt_const (v := a)).mul hd1).mul (k1 1 b)).congr (Eventually.of_forall fun ε => by
      simp only [Pi.mul_apply]; rw [mul_one_div])
  rcases i with _ | _
  · exact ⟨k0.congr (Eventually.of_forall fun ε => by simp only [photonSplit]),
      (k1 1 ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2)).congr
        (Eventually.of_forall fun ε => by simp only [photonSplit])⟩
  · exact ⟨(k1 (LC.dot P q : ℂ) ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2)).congr
        (Eventually.of_forall fun ε => by simp only [photonSplit]),
      (k2 (LC.dot P q : ℂ) (((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) ^ 2)).congr
        (Eventually.of_forall fun ε => by simp only [photonSplit])⟩

/-- **[P5.V.1.L2.c4]** The integral is linear in the two photon modes. -/
theorem ladF_linear {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x)
    (hq : 0 < qm) (Pp Pm : ℝ) {ε : ℂ} (hε : |ε.re| ≤ 1 / 4) (α β : ℂ) :
    ∫ q, ladF G α β Pp Pm x qm 0 ε q ∂ladMu =
      α * ∫ q, ladF G 1 0 Pp Pm x qm 0 ε q ∂ladMu + β * ∫ q, ladF G 0 1 Pp Pm x qm 0 ε q ∂ladMu := by
  have hI : ∀ a b : ℂ, Integrable (ladF G a b Pp Pm x qm 0 ε) ladMu := fun a b => by
    obtain ⟨B, hB, hb⟩ := ladF_dom hG hL hx hq a b Pp Pm
    exact hB.mono' (measurable_ladF hG 0 ε).aestronglyMeasurable (hb.mono fun q h => h 0 ε hε)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hI 1 0).const_mul α) ((hI 0 1).const_mul β)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [ladF, ladH, lker]
  ring

/-! ### The limit -/

/-- **[P5.V.1.L2.d4] The limit `E(Q)` of the exact ladder cut** for the witness: a convergent integral over the target leg
`(k⁺, k_T)`, `y = l⁺/X`, `r`, `w`, with the integrand [P5.V.1.L8.d2] at `η = 0`, `ε = 0`. The two photon modes have the
weights `A(0)` and `B(0)/2`. -/
noncomputable def ladE (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  ladNorm e 0 * ∫ v, ladF (edgeDens nf f) (photonSplit 4 T.P q Q i).1 ((photonSplit 4 T.P q Q i).2 / 2) T.P.plus T.P.minus
    (-q.plus) q.minus 0 0 v ∂ladMu

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L2] The exact ladder cut has the limit `E(Q)` at `ε = 0`**, for the witness, at every `Q > 0`, on every labelling. -/
theorem ladder_exact_tendsto (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    Tendsto (evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ))
      (𝓝[≠] 0) (𝓝 (ladE th.nf f (th.charge f) i x Q)) := by
  set K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ with hK
  have hG := struckDens_edge th.nf f
  have hxN : 0 < xNachtmann (edgeQuarkTarget th.nf f).m x Q := by unfold xNachtmann; positivity
  have hP := (edgeQuarkTarget th.nf f).Pplus_pos
  have hqm : 0 < K.q.minus := by
    change 0 < Q ^ 2 / (2 * xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus)
    positivity
  obtain ⟨X, hX⟩ : ∃ X, X = -K.q.plus := ⟨_, rfl⟩
  have hX' : K.q.plus = -X := by rw [hX, neg_neg]
  have hX0 : 0 < X := by
    have h : K.q.plus = -(xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus) := by
      change (photonMom _ _ _ _).plus = _
      simp [photonMom, hK, disKin]
    rw [hX, h, neg_neg]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ, A = fun ε => (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ → ℂ, B = fun ε => (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 := ⟨_, rfl⟩
  obtain ⟨a1, a2⟩ := analyticAt_photonSplit K.projectorP K.q K.Q K.i
  have hAa : AnalyticAt ℂ A 0 := by rw [hA]; exact a1.mul (by fun_prop)
  have hBa : AnalyticAt ℂ B 0 := by rw [hB]; exact a2.div_const
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = K.projectorP.plus := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = K.projectorP.minus := ⟨_, rfl⟩
  have hPP : K.projectorP = ⟨Pp, Pm, 0⟩ := by rw [hPp, hPm]; rfl
  obtain ⟨D₁, d1⟩ := ladF_holo hG (by norm_num) hX0 hqm 1 0 Pp Pm
  obtain ⟨D₂, d2⟩ := ladF_holo hG (by norm_num) hX0 hqm 0 1 Pp Pm
  let J : ℂ → ℂ := fun ε => ladNorm (th.charge f) ε *
    (A ε * (∫ q, ladF (edgeDens th.nf f) 1 0 Pp Pm X K.q.minus 0 ε q ∂ladMu) +
      B ε * ∫ q, ladF (edgeDens th.nf f) 0 1 Pp Pm X K.q.minus 0 ε q ∂ladMu)
  have hJ : AnalyticAt ℂ J 0 := (analyticAt_ladNorm _).mul ((hAa.mul d1.analyticAt).add (hBa.mul d2.analyticAt))
  have hJv : ∀ ε : ℂ, |ε.re| ≤ 1 / 4 → J ε = ladNorm (th.charge f) ε *
      ∫ q, ladF (edgeDens th.nf f) (A ε) (B ε) Pp Pm X K.q.minus 0 ε q ∂ladMu := fun ε hε => by
    rw [ladF_linear hG (by norm_num) hX0 hqm Pp Pm hε]
  have hJ0 : J 0 = ladE th.nf f (th.charge f) i x Q := by
    rw [hJv 0 (by simp), hA, hB, hX, hPp, hPm]
    simp only [mul_zero, sub_zero, mul_one]
    rfl
  obtain ⟨t, k, j, a, s, h1, h2, h3, F, r1, r2, r3⟩ := exists_cutForm_ladder ct (edgeQuarkTarget th.nf f)
    (gammaTarget_edge th.nf f) i x Q μ σV σH
  rw [← hK, hX'] at F
  have hv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), Tendsto (fun η : ℝ => ∫ b,
      hardValueOne radialDimReg t j (Pi.single j 1) b η ε ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (J ε)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))]
      with ε hε hb
    have hε' : |ε.re| ≤ 1 / 4 := (abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hb).le
    rw [hJv ε hε']
    refine ((tendsto_ladF (α := A ε) (β := B ε) (Pp := Pp) (Pm := Pm) hG (by norm_num) hX0 hqm hε').const_mul _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [integral_ladF hG (by norm_num) hX0 hqm η hε', ← integral_const_mul]
    let W : LF.Momentum → ℂ := fun p => ladNorm (th.charge f) ε * if 0 < p.1 - X then
      (((p.1 - X)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
        ladIn (edgeDens th.nf f) (A ε) (B ε) Pp Pm X K.q.minus η ε p y else 0
    have e1 := integral_one_loop t F.pdf F.ne F.all
      (fun b => hardValueOne radialDimReg t j (Pi.single j 1) b η ε) (fun p => W ((a : ℝ) • p)) (fun z => by
        rw [ladder_hardValueOne F rfl hPP hX0 hqm r1 r2 r3 z hη hε hε']
        simp only [W, hA, hB]
        rfl)
    exact ((e1.trans (integral_sign_smul F.ha W))).symm
  have hT := (termEvalD_eventuallyEq_of_one radialDimReg t F.pct F.ons F.shape (by rw [h2]; exact hμ)
    ((MeromorphicAt.const (1 : ℂ) 0).congr (Eventually.of_forall fun ε => (h3 ε).symm)) hJ.meromorphicAt hv).2
  have hc : ∀ ε, FR.couplingFactor μ ε (((ladderG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (ladderG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := fun ε => by
    rw [couplingFactor_relabel]; rfl
  have hcc : ContinuousAt (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)).continuousAt
  have hc0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  have hlim := (hcc.tendsto.mul hJ.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [hc0, one_mul, hJ0] at hlim
  refine hlim.congr' ?_
  rw [h1]
  filter_upwards [hT] with ε hε
  rw [evalD_single, one_smul, hε, h3, h2, one_mul]
  exact (congrArg (· * J ε) (hc ε)).symm

/-- **[P5.V.1.L5.d3] The limit `L(Q)` of the ladder remainder** for the witness: `E(Q)` minus the finite parts [P5.V.1.L4.a] of the
two region terms. -/
noncomputable def ladLim (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) : ℂ :=
  ladE nf f e i x Q - ladN e 0 * (regCoef i x * (∫ y, ladL x Q y) + regCoefB i x 0 * (wF * ladB x Q 0))

/-- **[P5.V.1.L9.a] The remainder of the ladder cut tends to `L(Q)`** at every `Q > 0`, on every labelling. -/
theorem ladder_remainder_limit (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1)
    (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    Tendsto (remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((ladderG f).relabel σV σH) i x Q μ)
      (𝓝[≠] 0) (𝓝 (ladLim th.nf f (th.charge f) i x Q)) :=
  ladder_remainder_tendsto th ren hξ f i hx hx1 hQ hμ σV σH (ladder_exact_tendsto th f ren.ct i hx hQ hμ σV σH)

/-- **[P5.V.1.L9] The cut sum of every ladder graph has a limit at `ε = 0`** for the witness, at every `Q > 0`: `0` for all arguments,
or `L(Q)` [P5.V.1.L5.d3] for all arguments. -/
theorem ladder_sum_tendsto (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1) (f : Fin th.nf)
    {G : FGraph th.nf} {T p q y z : Fin G.nV} (H : HasQuarkOrder G f .ladder T p q y z) :
    (∀ (i : StructFn) (x Q μ : ℝ), Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε) (𝓝[≠] 0) (𝓝 0)) ∨
      ∀ (i : StructFn) (x Q μ : ℝ), 0 < x → x < 1 → 0 < Q → 0 < μ → Tendsto (fun ε => ∑ s ∈ cutsOf th.nf 2 G,
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μ ε) (𝓝[≠] 0)
          (𝓝 (ladLim th.nf f (th.charge f) i x Q)) := by
  rcases ladder_cut_sum ren.ct f H with h | ⟨σV, σH, h⟩
  · left
    intro i x Q μ
    simp only [h]
    exact tendsto_const_nhds
  · right
    intro i x Q μ hx hx1 hQ hμ
    simp only [h]
    exact ladder_remainder_limit th ren hξ f i hx hx1 hQ hμ σV σH

end DISFact.NonVac
