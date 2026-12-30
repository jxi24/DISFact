import DISFact.Assembly.NonVacuityStruckValue
import DISFact.Assembly.NonVacuityStruckForm
import DISFact.Assembly.NonVacuityStruckLimit
import DISFact.Assembly.NonVacuityLimit
import DISFact.Assembly.HardKernelVertexRegionLimit

/-!
# [P5.V.1.S1] The real cut of the struck-line self-energy for the witness, near `ε = 0`

`struck_real_value`: on every labelling the value [GE.15] of the exact real cut is `μ^{2ε} J(ε)` near `ε = 0`, with one
function `J`. For `Re ε < 0`, `J` is an explicit constant times a Mellin integral over the virtuality of the final state.
`J` has one explicit simple pole and an analytic rest.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo

/-! ### The density of the witness -/

/-- **[P5.V.1.S1.d20]** The witness density as a function of `(k⁺, k⁻, k_T)`. -/
noncomputable def edgeDens (nf : ℕ) (f : Fin nf) (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (edgeQuarkTarget nf f).treeQuarkDensity f ⟨kp, u, v⟩

/-- **[P5.V.1.S1.d21]** The `k⁻` profile of the witness density. -/
noncomputable def edgeProf (u : ℝ) : ℝ := spacelikeCutoff u ^ 2 * Real.exp (-2 * |u|)

/-- **[P5.V.1.S1.h1]** Closed form with the support in `k⁺`. -/
theorem edgeDens_eq (nf : ℕ) (f : Fin nf) (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : edgeDens nf f kp u v =
    (((if 0 < kp ∧ kp ≤ 1 then 6 * (1 - kp) ^ 2 else 0) * Real.exp (-2 * ‖v‖ ^ 2) * edgeProf u : ℝ) : ℂ) := by
  unfold edgeDens
  split_ifs with h
  · rw [edgeQuarkTarget_density_eq nf f _ h.1 h.2, edgeProf]
    congr 1
    dsimp only
    rw [show -2 * (|u| + ‖v‖ ^ 2) = -2 * ‖v‖ ^ 2 + -2 * |u| by ring, Real.exp_add]
    ring
  · rw [treeQuarkDensity_support (edgeQuarkTarget_collinearScaling nf f) f]
    · simp
    · by_cases h1 : 0 < kp
      · right; exact not_le.1 fun h2 => h ⟨h1, h2⟩
      · left; exact not_lt.1 h1

/-- **[P5.V.1.S1.h2]** `|e^{-a} - e^{-b}| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (a - b)
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
    nlinarith
  rcases le_total a b with h | h
  · exact key ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key hb h

/-- **[P5.V.1.S1.h3]** The profile: values in `[0, 1]`, Lipschitz, `0` for `u ≥ 0`, continuous. -/
theorem edgeProf_props : (∀ u, 0 ≤ edgeProf u ∧ edgeProf u ≤ 1) ∧ (∀ u u', |edgeProf u - edgeProf u'| ≤ 4 * |u - u'|) ∧
    (∀ u, 0 ≤ u → edgeProf u = 0) ∧ Continuous edgeProf := by
  have h0 : ∀ u, 0 ≤ spacelikeCutoff u := fun u => by unfold spacelikeCutoff; exact le_min zero_le_one (le_max_left _ _)
  have h1 : ∀ u, spacelikeCutoff u ≤ 1 := fun u => min_le_left _ _
  have e0 : ∀ u : ℝ, Real.exp (-2 * |u|) ≤ 1 := fun u => Real.exp_le_one_iff.2 (by linarith [abs_nonneg u])
  refine ⟨fun u => ⟨by unfold edgeProf; positivity, ?_⟩, fun u u' => ?_, fun u hu => ?_, ?_⟩
  · unfold edgeProf
    exact (mul_le_mul (pow_le_one₀ (h0 u) (h1 u)) (e0 u) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  · unfold edgeProf
    have l1 := abs_spacelikeCutoff_sub_le u u'
    have l2 : |Real.exp (-2 * |u|) - Real.exp (-2 * |u'|)| ≤ 2 * |u - u'| := by
      have := abs_exp_neg_sub_le (a := 2 * |u|) (b := 2 * |u'|) (by positivity) (by positivity)
      rw [← mul_sub, abs_mul, abs_two] at this
      rw [neg_mul, neg_mul]
      exact this.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le u u') zero_le_two)
    have e : spacelikeCutoff u ^ 2 * Real.exp (-2 * |u|) - spacelikeCutoff u' ^ 2 * Real.exp (-2 * |u'|) =
        (spacelikeCutoff u - spacelikeCutoff u') * ((spacelikeCutoff u + spacelikeCutoff u') * Real.exp (-2 * |u|)) +
          spacelikeCutoff u' ^ 2 * (Real.exp (-2 * |u|) - Real.exp (-2 * |u'|)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (spacelikeCutoff u - spacelikeCutoff u'), abs_mul (spacelikeCutoff u' ^ 2)]
    have b1 : |(spacelikeCutoff u + spacelikeCutoff u') * Real.exp (-2 * |u|)| ≤ 2 := by
      rw [abs_of_nonneg (mul_nonneg (add_nonneg (h0 u) (h0 u')) (Real.exp_pos _).le)]
      nlinarith [h0 u, h0 u', h1 u, h1 u', e0 u, Real.exp_pos (-2 * |u|)]
    have b2 : |spacelikeCutoff u' ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (h0 u') (h1 u')
    have c1 := mul_le_mul l1 b1 (abs_nonneg _) (abs_nonneg _)
    have c2 := mul_le_mul b2 l2 (abs_nonneg _) zero_le_one
    linarith
  · unfold edgeProf spacelikeCutoff
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]; simp
  · unfold edgeProf spacelikeCutoff; fun_prop

/-- **[P5.V.1.S1.h4]** The profile is analytic from the right at every point. -/
theorem edgeProf_right (u₀ : ℝ) : ∃ g₀ : ℝ → ℝ, AnalyticAt ℝ g₀ u₀ ∧ edgeProf =ᶠ[𝓝[>] u₀] g₀ := by
  rcases le_or_gt 0 u₀ with h | h
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact edgeProf_props.2.2.1 u (h.trans (le_of_lt hu))
  have hexp : AnalyticAt ℝ (fun u : ℝ => Real.exp (2 * u)) u₀ :=
    (analyticAt_const.mul analyticAt_id).rexp
  rcases le_or_gt (-1) u₀ with h1 | h1
  · refine ⟨fun u => u ^ 2 * Real.exp (2 * u), (analyticAt_id.pow 2).mul hexp, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h] with u hu
    unfold edgeProf spacelikeCutoff
    rw [max_eq_right (by linarith [hu.2]), min_eq_right (by linarith [hu.1]), abs_of_neg hu.2, neg_sq]
    congr 2; ring
  · refine ⟨fun u => Real.exp (2 * u), hexp, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h1] with u hu
    unfold edgeProf spacelikeCutoff
    rw [max_eq_right (by linarith [hu.2]), min_eq_left (by linarith [hu.2]), abs_of_neg (by linarith [hu.2]), one_pow,
      one_mul]
    congr 1; ring

/-- **[P5.V.1.S1.h5] The witness density satisfies [P5.V.1.S1.d16].** -/
theorem struckDens_edge (nf : ℕ) (f : Fin nf) : StruckDens (edgeDens nf f) 6 24 := by
  obtain ⟨p1, p2, p3, p4⟩ := edgeProf_props
  have hc : ∀ (kp : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      0 ≤ (if 0 < kp ∧ kp ≤ 1 then 6 * (1 - kp) ^ 2 else 0) * Real.exp (-2 * ‖v‖ ^ 2) ∧
        (if 0 < kp ∧ kp ≤ 1 then 6 * (1 - kp) ^ 2 else 0) * Real.exp (-2 * ‖v‖ ^ 2) ≤ 6 := by
    intro kp v
    have e0 : Real.exp (-2 * ‖v‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v‖])
    have e1 := Real.exp_pos (-2 * ‖v‖ ^ 2)
    split_ifs with h
    · have h2 : (1 - kp) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
      exact ⟨by positivity, by nlinarith [sq_nonneg (1 - kp)]⟩
    · simp
  have hn : ∀ kp u v, ‖edgeDens nf f kp u v‖ ≤ 6 := fun kp u v => by
    rw [edgeDens_eq, norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc kp v).1 (p1 u).1)]
    exact (mul_le_mul (hc kp v).2 (p1 u).2 (p1 u).1 (by norm_num)).trans_eq (by norm_num)
  have hz : ∀ kp u v, 0 ≤ u → edgeDens nf f kp u v = 0 := fun kp u v hu => by rw [edgeDens_eq, p3 u hu]; simp
  refine ⟨?_, hn, fun kp u u' v => ?_, fun kp u v h => ?_, hz, fun kp v => ⟨?_, ⟨6, fun u => hn kp u v⟩, fun u hu => hz kp u v hu,
    fun u₀ => ?_⟩⟩
  · simp only [edgeDens_eq]
    refine measurable_ofReal.comp (Measurable.mul (Measurable.mul (Measurable.ite ?_ (by fun_prop) measurable_const)
      (by fun_prop)) (p4.measurable.comp (by fun_prop)))
    exact (measurableSet_lt (f := fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) measurable_const (by fun_prop)).inter
      (measurableSet_le (g := fun _ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => (1 : ℝ)) (by fun_prop) measurable_const)
  · rw [edgeDens_eq, edgeDens_eq, ← ofReal_sub, ← mul_sub, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc kp v).1]
    exact (mul_le_mul (hc kp v).2 (p2 u u') (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [edgeDens_eq]
    split_ifs with h1
    · rw [le_antisymm h1.2 h]; simp
    · simp
  · simp only [edgeDens_eq]; exact continuous_ofReal.comp (continuous_const.mul p4)
  · obtain ⟨g₀, a1, a2⟩ := edgeProf_right u₀
    refine ⟨fun u => (((if 0 < kp ∧ kp ≤ 1 then 6 * (1 - kp) ^ 2 else 0) * Real.exp (-2 * ‖v‖ ^ 2) * g₀ u : ℝ) : ℂ),
      (ofRealCLM.analyticAt _).comp (analyticAt_const.mul a1), ?_⟩
    filter_upwards [a2] with u hu
    rw [edgeDens_eq, hu]

/-! ### Meromorphy of the constants -/

/-- **[P5.V.1.S1.h6]** The constant [P5.V.1.S1.d12] is analytic at `0`. -/
theorem analyticAt_struckN (e : ℝ) : AnalyticAt ℂ (struckN (struckC e)) 0 := by
  have hpi : (Real.pi : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 Real.pi_pos
  have h2pi : (2 * Real.pi : ℂ) ∈ slitPlane := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_mem_slitPlane.2 (by positivity)
  have hG : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → 0 < (g 0).re → AnalyticAt ℂ (fun z => Gamma (g z)) 0 := fun hg h =>
    DR.analyticAt_Gamma_comp hg (Gamma_ne_zero_of_re_pos h)
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 - ε)) 0 := hG (by fun_prop) (by simp)
  have g2 : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 - ε)) 0 := hG (by fun_prop) (by simp)
  have g3 : AnalyticAt ℂ (fun ε : ℂ => Gamma (3 - 2 * ε)) 0 := hG (by fun_prop) (by simp)
  have hB : AnalyticAt ℂ (fun ε : ℂ => betaIntegral (2 - ε) (1 - ε)) 0 := by
    have h : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)) 0 :=
      (g2.mul g1).div g3 (Gamma_ne_zero_of_re_pos (by simp))
    refine h.congr ?_
    have hev : ∀ᶠ ε : ℂ in 𝓝 0, ε.re < 1 := (continuous_re.tendsto 0).eventually_lt_const (by simp)
    filter_upwards [hev] with ε hε
    have h3 : Gamma (3 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [Gamma_mul_Gamma_eq_betaIntegral (by simp; linarith) (by simp; linarith),
      show (2 - ε + (1 - ε) : ℂ) = 3 - 2 * ε by ring, mul_div_cancel_left₀ _ h3]
  unfold struckN loopNorm struckC
  have c1 : AnalyticAt ℂ (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) 0 := analyticAt_const.cpow (by fun_prop) h2pi
  have c2 : AnalyticAt ℂ (fun ε : ℂ => (Real.pi : ℂ) ^ (1 - ε)) 0 := analyticAt_const.cpow (by fun_prop) hpi
  have c3 : AnalyticAt ℂ (fun ε : ℂ => 8 * (1 - ε)) 0 := by fun_prop
  exact (((analyticAt_const.mul c1).mul ((analyticAt_const.mul c3).mul analyticAt_const)).mul analyticAt_const |>.mul
    (c2.div g1 (Gamma_ne_zero_of_re_pos (by simp)))).mul hB

/-- **[P5.V.1.S1.h7]** The coefficients of the two photon modes are meromorphic at `0`. -/
theorem meromorphicAt_struckAB {nf : ℕ} (K : Kin nf) : MeromorphicAt (struckA K) 0 ∧ MeromorphicAt (struckB K) 0 := by
  constructor
  · unfold struckA
    exact (meromorphicAt_photonSplit _ _ _ _).mul (AnalyticAt.meromorphicAt (by fun_prop))
  · unfold struckB
    refine MeromorphicAt.mul ?_ (MeromorphicAt.const _ _)
    have hd : MeromorphicAt (fun ε : ℂ => 4 - 2 * ε - 2) 0 := AnalyticAt.meromorphicAt (by fun_prop)
    have hd1 : MeromorphicAt (fun ε : ℂ => 4 - 2 * ε - 1) 0 := AnalyticAt.meromorphicAt (by fun_prop)
    have k1 : ∀ a b : ℂ, MeromorphicAt (fun ε : ℂ => a / ((4 - 2 * ε - 2) * b)) 0 := fun a b =>
      (MeromorphicAt.const a 0).div (hd.mul (MeromorphicAt.const b 0))
    have k2 : ∀ a b : ℂ, MeromorphicAt (fun ε : ℂ => a * (4 - 2 * ε - 1) / ((4 - 2 * ε - 2) * b)) 0 := fun a b =>
      ((MeromorphicAt.const a 0).mul hd1).div (hd.mul (MeromorphicAt.const b 0))
    generalize K.projectorP = P, K.q = q, K.Q = Q
    rcases K.i with _ | _
    · exact (k1 1 ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2)).congr (Eventually.of_forall fun ε => by
        simp only [photonSplit])
    · exact (k2 (LC.dot P q : ℂ) (((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2) ^ 2)).congr
        (Eventually.of_forall fun ε => by simp only [photonSplit])

/-! ### The value -/

/-- **[P5.V.1.S1.h8]** The integral over the target leg is linear in the two photon modes. -/
theorem outPsi_linear {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} (hG : StruckDens G M L) (hqm : 0 < qm)
    (α β : ℂ) {K : ℝ} (hK : 0 ≤ K) :
    outPsi G x qm α β K = α * outPsi G x qm 1 0 K + β * outPsi G x qm 0 1 K := by
  unfold outPsi
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_outH hG hqm hK).const_mul _)
    ((integrable_outH hG hqm hK).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [outH]
  split_ifs <;> ring

/-- **[P5.V.1.S1] The real cut of the struck line for the witness at `ε ≠ 0`.** Let `K` be the exact kinematic data,
`X_B = -q⁺` (Nachtmann `x`), and `Ψ₁`, `Ψ₂` the target-leg integrals [P5.V.1.S1.d18] of the two photon modes. There is one
meromorphic `J` with
* `J(ε) = N(ε) ∫₀^∞ dK K^{-1-ε} (α Ψ₁ + β Ψ₂)(K)` for `Re ε < 0`,
* `J = N (α (-Ψ₁(0) B^{-ε}/ε + H₁) + β (-Ψ₂(0) B^{-ε}/ε + H₂))` with `H₁`, `H₂` analytic for `Re ε < 1/2`,
* the value [GE.15] of the exact real cut is `μ^{2ε} J(ε)` near `ε = 0`, on every labelling. -/
theorem struck_real_value (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) :
    let K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ
    let Ψ := outPsi (edgeDens th.nf f) (-K.q.plus) K.q.minus
    ∃ (J H₁ H₂ : ℂ → ℂ) (B : ℝ), 0 < B ∧ MeromorphicAt J 0 ∧
      (∀ ε : ℂ, ε.re < 1 / 2 → AnalyticAt ℂ H₁ ε ∧ AnalyticAt ℂ H₂ ε) ∧
      (∀ ε : ℂ, J ε = struckN (struckC (th.charge f)) ε *
        (struckA K ε * (-(Ψ 1 0 0 * (B : ℂ) ^ (-ε) / ε) + H₁ ε) +
          struckB K ε * (-(Ψ 0 1 0 * (B : ℂ) ^ (-ε) / ε) + H₂ ε))) ∧
      (∀ ε : ℂ, ε.re < 0 → J ε = struckN (struckC (th.charge f)) ε * mellin (Ψ (struckA K ε) (struckB K ε)) (-ε)) ∧
      ∀ (σV : Equiv.Perm (Fin (struckG f).g.nV)) (σH : Equiv.Perm (Fin (struckG f).g.nH)),
        evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) ((struckG f).relabel σV σH) i x Q μ) =ᶠ[𝓝[≠] 0]
          fun ε => FR.couplingFactor μ ε 2 * J ε := by
  intro K Ψ
  have hG := struckDens_edge th.nf f
  have hxN : 0 < xNachtmann (edgeQuarkTarget th.nf f).m x Q := by unfold xNachtmann; positivity
  have hP := (edgeQuarkTarget th.nf f).Pplus_pos
  have hqm : 0 < K.q.minus := by
    change 0 < Q ^ 2 / (2 * xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus)
    positivity
  set X := -K.q.plus with hX
  set B := 2 * |1 - X| * K.q.minus + 1 with hBd
  have hB : 0 < B := by positivity
  have hpole : ∀ α β : ℂ, ∃ H : ℂ → ℂ, (∀ ε : ℂ, ε.re < 1 / 2 → AnalyticAt ℂ H ε) ∧ ∀ ε : ℂ, ε.re < 0 →
      MellinConvergent (Ψ α β) (-ε) ∧ mellin (Ψ α β) (-ε) = -(Ψ α β 0 * (B : ℂ) ^ (-ε) / ε) + H ε := by
    intro α β
    obtain ⟨p1, ⟨C, p2⟩, p3, C', -, p4⟩ := outPsi_props (x := X) (α := α) (β := β) hG (by norm_num) hqm
    exact mellin_pole p1 hB p2 (fun T hT => p3 T (by linarith)) p4
  obtain ⟨H₁, a1, m1⟩ := hpole 1 0
  obtain ⟨H₂, a2, m2⟩ := hpole 0 1
  have hBc : (B : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hB
  have hpw : MeromorphicAt (fun ε : ℂ => (B : ℂ) ^ (-ε)) 0 :=
    (analyticAt_const.cpow analyticAt_id.neg hBc).meromorphicAt
  have hid : MeromorphicAt (fun ε : ℂ => ε) 0 := analyticAt_id.meromorphicAt
  obtain ⟨mA, mB⟩ := meromorphicAt_struckAB K
  let J : ℂ → ℂ := fun ε => struckN (struckC (th.charge f)) ε *
    (struckA K ε * (-(Ψ 1 0 0 * (B : ℂ) ^ (-ε) / ε) + H₁ ε) + struckB K ε * (-(Ψ 0 1 0 * (B : ℂ) ^ (-ε) / ε) + H₂ ε))
  have hJ : MeromorphicAt J 0 :=
    (analyticAt_struckN _).meromorphicAt.mul
      ((mA.mul ((((MeromorphicAt.const _ 0).mul hpw).div hid).neg.add (a1 0 (by simp)).meromorphicAt)).add
        (mB.mul ((((MeromorphicAt.const _ 0).mul hpw).div hid).neg.add (a2 0 (by simp)).meromorphicAt)))
  have hJm : ∀ ε : ℂ, ε.re < 0 → J ε = struckN (struckC (th.charge f)) ε *
      mellin (Ψ (struckA K ε) (struckB K ε)) (-ε) := by
    intro ε hε
    obtain ⟨c1, e1⟩ := m1 ε hε
    obtain ⟨c2, e2⟩ := m2 ε hε
    have e : mellin (Ψ (struckA K ε) (struckB K ε)) (-ε) =
        struckA K ε * mellin (Ψ 1 0) (-ε) + struckB K ε * mellin (Ψ 0 1) (-ε) := by
      unfold mellin
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (Integrable.const_mul c1 _) (Integrable.const_mul c2 _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
      have hl : Ψ (struckA K ε) (struckB K ε) T = _ := outPsi_linear hG hqm _ _ (le_of_lt hT)
      simp only [smul_eq_mul]
      rw [hl]; ring
    rw [e, e1, e2]
  refine ⟨J, H₁, H₂, B, hB, hJ, fun ε hε => ⟨a1 ε hε, a2 ε hε⟩, fun _ => rfl, hJm, fun σV σH => ?_⟩
  obtain ⟨t, k, j, a, s, h1, h2, h3, F⟩ := exists_exactForm_struck ct (edgeQuarkTarget th.nf f)
    (gammaTarget_edge th.nf f) i x Q μ σV σH
  have hv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), Tendsto (fun η : ℝ => ∫ b,
      hardValueOne radialDimReg t j (Pi.single j 1) b η ε ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (J ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hJm ε hε]
    refine (tendsto_outer (x := X) (α := struckA K ε) (β := struckB K ε) hG (by norm_num) hqm hε _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    let W : LF.Momentum → ℂ := fun p => if 0 < p.1 - X then struckN (struckC (th.charge f)) ε / (p.1 - X : ℝ) *
        radInt (fun u => edgeDens th.nf f p.1 u p.2) (p.1 - X) (‖p.2‖ ^ 2) K.q.minus η (struckA K ε) (struckB K ε) ε else 0
    have e1 := integral_one_loop t F.pdf F.ne F.all
      (fun b => hardValueOne radialDimReg t j (Pi.single j 1) b η ε) (fun p => W ((a : ℝ) • p)) (fun z => by
        rw [F.hardValueOne_eq z hη hε (hG.slice _ _), ← sub_neg_eq_add]
        rfl)
    exact ((e1.trans (integral_sign_smul F.ha W))).symm
  have hT := (termEvalD_eventuallyEq_of_one radialDimReg t F.pct F.ons F.shape (by rw [h2]; exact hμ)
    ((MeromorphicAt.const (1 : ℂ) 0).congr (Eventually.of_forall fun ε => (h3 ε).symm)) hJ hv).2
  have hc : ∀ ε, FR.couplingFactor μ ε (((struckG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (struckG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := fun ε => by
    rw [couplingFactor_relabel]; rfl
  rw [h1]
  filter_upwards [hT] with ε hε
  rw [evalD_single, one_smul, hε, h3, h2, one_mul]
  exact congrArg (· * J ε) (hc ε)

end DISFact.NonVac
