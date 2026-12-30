import DISFact.Assembly.NonVacuityVertexRealLim
import DISFact.Assembly.NonVacuityVertexPole

/-!
# [P5.V.1.X7] The exact real cut of the vertex graph near `ε = 0`

`real_exact_value`: for the witness, on every labelling, the evaluator is `(g μ^ε)²`-factor times `-J(ε)/ε + A(ε)` near `ε = 0`, with
explicit `J` (jet pole of the struck quark, `K² → 0`) and `A`, both analytic at `ε = 0`. `J(0)` is an explicit integral over
`(k⁺, k_T)` and `y`; there `-S² = y Q² + (1-y) |k²|`, the bracket of the Feynman parameters of the virtual cut.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.DR _root_.DISFact.CatEarsResidue NonVacuityPdf

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L L' x qm Pp Pm : ℝ}

/-- **[P5.V.1.X7.9a]** The numerators as complex functions are smooth. -/
theorem contDiff_realNc (i : Fin 6) : ContDiff ℝ (↑(⊤ : ℕ∞)) fun q => (realN Pp Pm x qm i q : ℂ) :=
  ofRealCLM.contDiff.comp (contDiff_realN i)

/-- **[P5.V.1.X7.9b]** The amplitude is linear in the numerator. -/
theorem polA_sum (c : Fin 6 → ℂ) (N : Fin 6 → ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (p : LF.Momentum) (y σ θ : ℝ) :
    polA G (fun q => ∑ i, c i * N i q) x qm p y σ θ = ∑ i, c i * polA G (N i) x qm p y σ θ := by
  unfold polA
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **[P5.V.1.X7.9c]** `R` and the rest are linear in the numerator, near `ε = 0`. -/
theorem real_linear (hG : StruckDens G M L) (hL : 0 ≤ L) (hG' : QuadDens G L') (hL' : 0 ≤ L') (hx : 0 < x) (hq : 0 < qm)
    (A B δ : ℂ) {ε : ℂ} (hε : ‖ε‖ < 1 / 8) :
    realRes G (realNum Pp Pm x qm A B δ) x qm ε = ∑ i, realCoef A B δ i * realRes G (fun q => (realN Pp Pm x qm i q : ℂ)) x qm ε ∧
    realRest G (realNum Pp Pm x qm A B δ) x qm ε = ∑ i, realCoef A B δ i * realRest G (fun q => (realN Pp Pm x qm i q : ℂ)) x qm ε := by
  have hm : ε ∈ Metric.ball (0 : ℂ) (1 / 8) := mem_ball_zero_iff.2 hε
  constructor
  · unfold realRes
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change _ * (_ * polA G (fun q => ∑ i, realCoef A B δ i * (realN Pp Pm x qm i q : ℂ)) x qm _ _ _ _) = _
      simp only [polA_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _
      obtain ⟨b, hb⟩ := realRes_holo hG hL hx hq (contDiff_realNc (Pp := Pp) (Pm := Pm) (x := x) (qm := qm) i).continuous
      exact (hb.bound_integrable.mono' (hb.meas ε hm) (hb.bound.mono fun v h => h ε hm)).const_mul _
  · unfold realRest
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      change _ * (polA G (fun q => ∑ i, realCoef A B δ i * (realN Pp Pm x qm i q : ℂ)) x qm _ _ _ _ -
        polA G (fun q => ∑ i, realCoef A B δ i * (realN Pp Pm x qm i q : ℂ)) x qm _ _ _ _) = _
      simp only [polA_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _
      obtain ⟨b, hb⟩ := realRest_holo hG hG' hL' hx hq (contDiff_realNc (Pp := Pp) (Pm := Pm) (x := x) (qm := qm) i)
      exact (hb.bound_integrable.mono' (hb.meas ε hm) (hb.bound.mono fun v h => h ε hm)).const_mul _

/-- **[P5.V.1.X7.9d]** The constant of the cut is analytic at `ε = 0`. -/
theorem analyticAt_genNorm (c : ℂ) : AnalyticAt ℂ (genNorm c) 0 := by
  have h2 : (2 * Real.pi : ℂ) ∈ slitPlane := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have h1 : AnalyticAt ℂ RegionReal.loopNorm 0 := by
    unfold RegionReal.loopNorm
    exact analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) h2)
  have h4 : AnalyticAt ℂ (fun ε : ℂ => sphereArea (1 - 2 * ε)) 0 :=
    AnalyticAt.comp_of_eq (analyticAt_sphereArea (1 - 2 * 0)) (f := fun ε : ℂ => 1 - 2 * ε) (by fun_prop) rfl
  exact ((h1.mul analyticAt_const).mul analyticAt_const).mul h4

/-! ### The two functions of the final form -/

/-- **[P5.V.1.X7.d29]** The coefficients [P5.V.1.X7.d14] of the witness at `ε`. -/
noncomputable def realC (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q : ℝ) (ε : ℂ) : Fin 6 → ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  realCoef (photonSplit (4 - 2 * ε) T.P q Q i).1 (photonSplit (4 - 2 * ε) T.P q Q i).2 ε

/-- **[P5.V.1.X7.d30] The jet residue function `J(ε)`** of the exact real cut of the witness: constant, `(q⁻)^{-ε}`, `Θ(ε)` and the
integrals [P5.V.1.X7.d26] of the six numerators over `(k⁺, k_T)` and `y` at `K² = 0`. -/
noncomputable def realJet (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  genNorm (virtC e) ε * ((q.minus : ℂ) ^ (-ε) * sinInt ε * ∑ m, realC nf f i x Q ε m *
    realRes (edgeDens nf f) (fun z => (realN T.P.plus T.P.minus (-q.plus) q.minus m z : ℂ)) (-q.plus) q.minus ε)

/-- **[P5.V.1.X7.d31] The analytic rest `A(ε)`** of the exact real cut of the witness. -/
noncomputable def realReg (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  genNorm (virtC e) ε * ∑ m, realC nf f i x Q ε m *
    realRest (edgeDens nf f) (fun z => (realN T.P.plus T.P.minus (-q.plus) q.minus m z : ℂ)) (-q.plus) q.minus ε

/-- **[P5.V.1.X7.9e]** Signs of the photon momentum of the witness. -/
theorem photon_signs (nf : ℕ) (f : Fin nf) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    0 < -(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus ∧
      0 < (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus := by
  have hxN : 0 < xNachtmann (edgeQuarkTarget nf f).m x Q := by unfold xNachtmann; positivity
  have hP := (edgeQuarkTarget nf f).Pplus_pos
  constructor
  · simp only [photonMom, neg_neg]; positivity
  · simp only [photonMom]; positivity

/-- **[P5.V.1.X7.9f] `J` and `A` are analytic at `ε = 0`.** -/
theorem analyticAt_real (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    AnalyticAt ℂ (realJet nf f e i x Q) 0 ∧ AnalyticAt ℂ (realReg nf f e i x Q) 0 := by
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  have hG := struckDens_edge nf f
  obtain ⟨a1, a2⟩ := analyticAt_photonSplit (edgeQuarkTarget nf f).P
    (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i
  have hc : ∀ m, AnalyticAt ℂ (fun ε => realC nf f i x Q ε m) 0 := by
    intro m
    unfold realC realCoef
    fin_cases m <;> dsimp <;> fun_prop
  constructor
  · unfold realJet
    refine (analyticAt_genNorm _).mul (((analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 h2)).mul
      analyticAt_sinInt.1).mul (Finset.analyticAt_fun_sum _ fun m _ => (hc m).mul ?_))
    obtain ⟨b, hb⟩ := realRes_holo hG (by norm_num) h1 h2 (contDiff_realNc (Pp := (edgeQuarkTarget nf f).P.plus)
      (Pm := (edgeQuarkTarget nf f).P.minus) m).continuous
    exact hb.analyticAt
  · unfold realReg
    refine (analyticAt_genNorm _).mul (Finset.analyticAt_fun_sum _ fun m _ => (hc m).mul ?_)
    obtain ⟨b, hb⟩ := realRest_holo hG (quadDens_edge nf f) (by norm_num) h1 h2 (contDiff_realNc (Pp := (edgeQuarkTarget nf f).P.plus)
      (Pm := (edgeQuarkTarget nf f).P.minus) m)
    exact hb.analyticAt

/-- **[P5.V.1.X7.9g]** The final form at fixed `ε` in terms of the full numerator [P5.V.1.X7.d15]. -/
theorem real_final_form (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) {ε : ℂ}
    (hε : ‖ε‖ < 1 / 8) :
    let T := edgeQuarkTarget nf f
    let q := photonMom T.Pplus T.m x Q
    let n := realNum T.P.plus T.P.minus (-q.plus) q.minus (photonSplit (4 - 2 * ε) T.P q Q i).1 (photonSplit (4 - 2 * ε) T.P q Q i).2 ε;
    (-(realJet nf f e i x Q ε / ε) + realReg nf f e i x Q ε) = genNorm (virtC e) ε * (-((q.minus : ℂ) ^ (-ε) / ε) * sinInt ε *
      realRes (edgeDens nf f) n (-q.plus) q.minus ε + realRest (edgeDens nf f) n (-q.plus) q.minus ε) := by
  intro T q n
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  obtain ⟨l1, l2⟩ := real_linear (Pp := T.P.plus) (Pm := T.P.minus) (struckDens_edge nf f) (by norm_num) (quadDens_edge nf f)
    (by norm_num) h1 h2 (photonSplit (4 - 2 * ε) T.P q Q i).1 (photonSplit (4 - 2 * ε) T.P q Q i).2 ε hε
  have key : ∀ N p θ a b : ℂ, -(N * (p * θ * a) / ε) + N * b = N * (-(p / ε) * θ * a + b) := fun N p θ a b => by ring
  refine Eq.trans ?_ (congrArg₂ (fun a b => genNorm (virtC e) ε * (-((q.minus : ℂ) ^ (-ε) / ε) * sinInt ε * a + b)) l1 l2).symm
  exact key _ _ _ _ _

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X7] The exact real cut of the vertex graph near `ε = 0`**, for the witness, at every `Q > 0`, on every labelling: a
simple pole with an explicit residue function, plus an analytic function. -/
theorem real_exact_value (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ) ε =
      FR.couplingFactor μ ε 2 * (-(realJet th.nf f (th.charge f) i x Q ε / ε) + realReg th.nf f (th.charge f) i x Q ε) := by
  set K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ with hK
  have hG := struckDens_edge th.nf f
  obtain ⟨s1, hqm⟩ := photon_signs th.nf f hx hQ
  obtain ⟨X, hX⟩ : ∃ X, X = -K.q.plus := ⟨_, rfl⟩
  have hX' : K.q.plus = -X := by rw [hX, neg_neg]
  have hX0 : 0 < X := by rw [hX]; exact s1
  have hqm' : 0 < K.q.minus := hqm
  have hPP : K.projectorP = ⟨K.projectorP.plus, K.projectorP.minus, 0⟩ := rfl
  obtain ⟨aJ, aA⟩ := analyticAt_real th.nf f (th.charge f) i hx hQ
  let J : ℂ → ℂ := fun ε => -(realJet th.nf f (th.charge f) i x Q ε / ε) + realReg th.nf f (th.charge f) i x Q ε
  have hJ : MeromorphicAt J 0 := (aJ.meromorphicAt.div (MeromorphicAt.id 0)).neg.add aA.meromorphicAt
  obtain ⟨t, k, j, a, s, h1, h2, h3, F, r1, r2, r3⟩ := exists_cutForm_real ct (edgeQuarkTarget th.nf f)
    (gammaTarget_edge th.nf f) i x Q μ σV σH
  rw [← hK, hX'] at F
  have hv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), Tendsto (fun η : ℝ => ∫ b,
      hardValueOne radialDimReg t j (Pi.single j 1) b η ε ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (J ε)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8))]
      with ε hε hb
    have hεn : ‖ε‖ < 1 / 8 := mem_ball_zero_iff.1 hb
    have hε8 : |ε.re| < 1 / 8 := (abs_re_le_norm ε).trans_lt hεn
    have hε' : |ε.re| ≤ 1 / 4 := hε8.le.trans (by norm_num)
    obtain ⟨n, hn⟩ : ∃ n, n = realNum K.projectorP.plus K.projectorP.minus X K.q.minus
      (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε := ⟨_, rfl⟩
    have hnc : ContDiff ℝ (↑(⊤ : ℕ∞)) n := by rw [hn]; exact contDiff_realNum _ _ _
    have hJv : J ε = genNorm (virtC (th.charge f)) ε * (-((K.q.minus : ℂ) ^ (-ε) / ε) * sinInt ε *
        realRes (edgeDens th.nf f) n X K.q.minus ε + realRest (edgeDens th.nf f) n X K.q.minus ε) := by
      rw [hn, hX]
      exact real_final_form th.nf f (th.charge f) i hx hQ hεn
    rw [hJv]
    refine ((tendsto_real hG (by norm_num) hX0 hqm' hnc hε hε8).const_mul _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hKs := contDiff_realKer (x := X) (qm := K.q.minus) hη hnc
    rw [integral_genF hG hX0 hqm' hKs.continuous hε', ← integral_const_mul]
    let W : LF.Momentum → ℂ := fun p => genNorm (virtC (th.charge f)) ε * if 0 < p.1 - X then
      (((p.1 - X)⁻¹ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
        genIn (edgeDens th.nf f) (realKer X K.q.minus η n) X K.q.minus ε p y else 0
    have hPre : OnShellPre (realPre K f) (K.T.treeQuarkDensity f) (realKer X K.q.minus η n) X K.q.minus (virtC (K.charge f)) ε η := by
      rw [hn]; exact realPre_onShell K f hPP ε η
    have e1 := integral_one_loop t F.pdf F.ne F.all
      (fun b => hardValueOne radialDimReg t j (Pi.single j 1) b η ε) (fun p => W ((a : ℝ) • p))
      (fun z => gen_hardValueOne F rfl hKs hX0 hqm' r1 r2 r3 z hη hε hε' hPre)
    exact ((e1.trans (integral_sign_smul F.ha W))).symm
  have hT := (termEvalD_eventuallyEq_of_one radialDimReg t F.pct F.ons F.shape (by rw [h2]; exact hμ)
    ((MeromorphicAt.const (1 : ℂ) 0).congr (Eventually.of_forall fun ε => (h3 ε).symm)) hJ hv).2
  have hc : ∀ ε, FR.couplingFactor μ ε (((outerLeftG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (outerLeftG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := fun ε => by
    rw [couplingFactor_relabel]; rfl
  rw [h1]
  filter_upwards [hT] with ε hε
  rw [evalD_single, one_smul, hε, h3, h2, one_mul]
  exact congrArg (· * J ε) (hc ε)

/-! ### The residue at `ε = 0` -/

/-- **[P5.V.1.X7.10a] The virtuality on the jet pole.** At `K² = 0`, with `u = k⁻`, `X = K⁺` and `kk = -k² = 2(X q⁻ - x u)`, the
propagator is `-S² = y Q² + (1-y) (-k²)`, `Q² = 2 x q⁻`. -/
theorem realS_jet {p : LF.Momentum} (hX : 0 < p.1 - x) (y : ℝ) :
    realS x qm (polPt x p y 0 0) = -(y * (2 * x * qm) + (1 - y) * (2 * ((p.1 - x) * qm - x * polU x qm p 0))) ∧
      2 * ((p.1 - x) * qm - x * polU x qm p 0) = ‖p.2‖ ^ 2 - 2 * p.1 * polU x qm p 0 := by
  constructor
  · unfold realS lkS polPt genPt lcm' polU
    simp only [mul_zero, Real.sqrt_zero, zero_mul, zero_add, add_zero, sub_zero]
    field_simp
    ring
  · unfold polU
    simp only [mul_zero, zero_add]
    field_simp
    ring

/-- **[P5.V.1.X7.10b] The metric numerators on the jet pole** are equal: `(1-y) K⁻ (x K⁻ - X q⁻)`. So [P5.V.1.X5.d1] is `-2` times it
there, for every `ε`. -/
theorem realN_jet {p : LF.Momentum} (hX : 0 < p.1 - x) (y : ℝ) :
    realN Pp Pm x qm 0 (polPt x p y 0 0) = (1 - y) * (polU x qm p 0 + qm) * (x * (polU x qm p 0 + qm) - (p.1 - x) * qm) ∧
      realN Pp Pm x qm 1 (polPt x p y 0 0) = (1 - y) * (polU x qm p 0 + qm) * (x * (polU x qm p 0 + qm) - (p.1 - x) * qm) := by
  constructor
  · unfold polPt genPt lcm' polU
    simp only [realN, lkD, mul_zero, Real.sqrt_zero, zero_mul, zero_add, add_zero, sub_zero, sub_add_cancel, zero_div]
    field_simp
  · unfold polPt genPt lcm' polU
    simp only [realN, mul_zero, Real.sqrt_zero, zero_mul, zero_add, add_zero, sub_zero, sub_add_cancel, zero_div]
    field_simp
    ring

/-- **[P5.V.1.X7.10c]** `R(0)` is the integral over `(k⁺, k_T)` and `y` of `1/(2X)` times the amplitude at `K² = 0`. -/
theorem realRes_zero (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) : realRes G n x qm 0 = ∫ v : LF.Momentum × ℝ,
    (if 0 < v.1.1 - x then (((2 * (v.1.1 - x))⁻¹ : ℝ) : ℂ) else 0) * polA G n x qm v.1 v.2 0 0
      ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  unfold realRes
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [polX, neg_zero, cpow_zero, one_mul, zero_sub]
  congr 1
  split_ifs
  · rw [cpow_neg_one, ofReal_inv]
  · rfl

/-- **[P5.V.1.X7.10] The residue of the jet pole at `ε = 0`:** `J(0) = N π R(0)` with the full numerator [P5.V.1.X7.d15]; `R(0)` is
the explicit integral [P5.V.1.X7.10c]. -/
theorem realJet_zero (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    let T := edgeQuarkTarget nf f
    let q := photonMom T.Pplus T.m x Q
    realJet nf f e i x Q 0 = genNorm (virtC e) 0 * (Real.pi * realRes (edgeDens nf f)
      (realNum T.P.plus T.P.minus (-q.plus) q.minus (photonSplit 4 T.P q Q i).1 (photonSplit 4 T.P q Q i).2 0)
        (-q.plus) q.minus 0) := by
  intro T q
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  have e4 : (4 - 2 * (0 : ℂ)) = 4 := by ring
  have h0 : ‖(0 : ℂ)‖ < 1 / 8 := by rw [norm_zero]; norm_num
  have l1 := (real_linear (Pp := T.P.plus) (Pm := T.P.minus) (struckDens_edge nf f) (by norm_num) (quadDens_edge nf f)
    (by norm_num) h1 h2 (photonSplit 4 T.P q Q i).1 (photonSplit 4 T.P q Q i).2 0 h0).1
  rw [l1]
  unfold realJet realC
  dsimp only
  rw [e4, neg_zero, cpow_zero, one_mul, analyticAt_sinInt.2]

/-- **[P5.V.1.X7.11] What is left for the first vertex order.** If the virtual cut with its UV pole subtracted is `J'(ε)/ε + V(ε)`,
both analytic, and its jet residue is that of the real cut, `J'(0) = J(0)`, then [P5.V.1.X4.d9] has a limit at `ε = 0`. -/
theorem vtxExact_tendsto_of_virtual (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH))
    (Γ₂ : CutGraph th.nf) {J' V : ℂ → ℂ} (hJ : AnalyticAt ℂ J' 0) (hV : AnalyticAt ℂ V 0)
    (h0 : J' 0 = realJet th.nf f (th.charge f) i x Q 0)
    (h : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) Γ₂ i x Q μ) ε -
      poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ *
        (vtxK * evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0)) =
          FR.couplingFactor μ ε 2 * (J' ε / ε + V ε)) :
    Tendsto (vtxExact ct f i ((outerLeftG f).relabel σV σH) Γ₂ x Q μ) (𝓝[≠] 0)
      (𝓝 (deriv J' 0 - deriv (realJet th.nf f (th.charge f) i x Q) 0 + realReg th.nf f (th.charge f) i x Q 0 + V 0)) := by
  obtain ⟨aJ, aA⟩ := analyticAt_real th.nf f (th.charge f) i hx hQ
  have hcc : ContinuousAt (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)).continuousAt
  have hc0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  have hs : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → Tendsto (fun ε => (g ε - g 0) / ε) (𝓝[≠] 0) (𝓝 (deriv g 0)) := fun hg => by
    have := hasDerivAt_iff_tendsto_slope.1 hg.differentiableAt.hasDerivAt
    refine this.congr fun ε => ?_
    rw [slope_def_field, sub_zero]
  have hl := (hcc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul ((((hs hJ).sub (hs aJ)).add
    (aA.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))).add
      (hV.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))))
  rw [hc0, one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [real_exact_value th f ct i hx hQ hμ σV σH, h] with ε h1 h2
  rw [vtxExact, h1, add_sub_assoc, h2, h0]
  ring

end DISFact.NonVac
