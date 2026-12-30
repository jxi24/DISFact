import DISFact.Assembly.NonVacuityVertexVirtUV
import DISFact.Assembly.NonVacuityStruckBorn
import DISFact.Assembly.NonVacuityVertexPole

/-!
# [P5.V.1.X6.10] The exact virtual vertex cut: the UV pole cancels, the jet pole is left for the real cut
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X6.h80]** An analytic function over `ε` is its value at `0` over `ε` plus an analytic function. -/
theorem exists_laurent {Φ Ψ : ℂ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : AnalyticAt ℂ Ψ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ ε : ℂ, ε ≠ 0 → Φ ε / ε + Ψ ε = Φ 0 / ε + H ε := by
  obtain ⟨p, hp⟩ := h1
  refine ⟨fun ε => dslope Φ 0 ε + Ψ ε, hp.dslope_fslope.analyticAt.add h2, fun ε hε => ?_⟩
  beta_reduce
  rw [dslope_of_ne _ hε, slope_def_field, sub_zero]
  ring

/-- **[P5.V.1.X6.d47] The residue of the real cut at the jet pole,** as it must be to cancel the one of the virtual cut. -/
noncomputable def jetRes {nf : ℕ} (K : Kin nf) (C : ℂ) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  virtNrm C 0 * ∫ q, virtJet G (photonSplit 4 K.projectorP K.q K.Q K.i).1 (photonSplit 4 K.projectorP K.q K.Q K.i).2
    K.projectorP.plus K.projectorP.minus (-K.q.plus) K.q.minus q.1 q.2 ∂virtMu2

/-- **[P5.V.1.X6.h81]** The constant of the UV pole: `1/4` of the prefactor is the constant of the UV value on the Born graph. -/
theorem virtNrm_uv (e : ℝ) :
    virtNrm (virtC e) 0 / 4 = CatEarsResidue.poleFactor 0 * ((Real.pi : ℂ)⁻¹ * (vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2)))) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hF : ∀ n : ℕ, ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 := hF 3
  have h5 := hF 5
  have h6 := hF 6
  have h12 := hF 12
  simp only [virtNrm, virtC, loopNorm, CatEarsResidue.poleFactor, handbagConst, vtxK, FR.CF_eq, mul_zero, neg_zero, cpow_zero, add_zero,
    Gamma_one, mul_one, Nat.cast_mul]
  generalize ((Nat.factorial 3 : ℕ) : ℂ) = a3 at *
  generalize ((Nat.factorial 5 : ℕ) : ℂ) = a5 at *
  generalize ((Nat.factorial 6 : ℕ) : ℂ) = a6 at *
  generalize ((Nat.factorial 12 : ℕ) : ℂ) = a12 at *
  field_simp
  ring

/-- **[P5.V.1.X6.h82]** The Born integral of [P5.V.1.X6.9] is [P5.V.1.S1.d18] at `K = 0`. -/
theorem integral_born (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pm X qm : ℝ) :
    ∫ m : LF.Momentum, vDens G X qm m * ((A * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) : ℝ) + B * Pm ^ 2 * (m.1 - X)) / (4 * (m.1 - X))) =
      1 / 4 * outPsi G X qm A (B * (Pm : ℂ) ^ 2) 0 := by
  unfold outPsi
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [vDens, outH, zero_add]
  split_ifs with h
  · have h2 : (m.1 : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 h.ne'
    push_cast
    field_simp
  · simp

/-- **[P5.V.1.X6.h83]** Poles of [P5.V.1.X6.d41] with analytic weights `N`, `a`, `b`, and a UV value `P/ε` with the Born residue. -/
theorem virtPol_laurent {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ} (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X)
    (hq : 0 < qm) (Pp Pm : ℝ) {N a b P : ℂ → ℂ} (hN : AnalyticAt ℂ N 0) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hP : AnalyticAt ℂ P 0) (hc : N 0 * (1 / 4 * outPsi G X qm (a 0) (b 0 * (Pm : ℂ) ^ 2) 0) = P 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ ε : ℂ, ε ≠ 0 →
      N ε * (a ε * virtPol G 1 0 Pp Pm X qm ε + b ε * virtPol G 0 1 Pp Pm X qm ε) - P ε / ε =
        -(N 0 * ∫ q, virtJet G (a 0) (b 0) Pp Pm X qm q.1 q.2 ∂virtMu2) / ε + H ε := by
  obtain ⟨⟨_, j1⟩, ⟨_, r1⟩, ⟨_, h1⟩, ⟨_, u1⟩⟩ := dominated_fams hG hL hX hq 1 0 Pp Pm
  obtain ⟨⟨_, j2⟩, ⟨_, r2⟩, ⟨_, h2⟩, ⟨_, u2⟩⟩ := dominated_fams hG hL hX hq 0 1 Pp Pm
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 8) := Metric.mem_ball_self (by norm_num)
  have e1 := integral_lin (A := a 0) (B := b 0) (j1.integrable hb0) (j2.integrable hb0)
    fun q => (fams_lin G (a 0) (b 0) Pp Pm X qm 0 q.1 q.2 0).1
  have e2 := integral_lin (A := a 0) (B := b 0) (u1.integrable hb0) (u2.integrable hb0)
    fun q => (fams_lin G (a 0) (b 0) Pp Pm X qm 0 q.1 q.2.1 q.2.2).2.2.2
  have e3 := integral_poles (a 0) (b 0) Pp Pm hG hL hX hq
  rw [integral_born, e1, e2] at e3
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 + ε)) 0 := DR.analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero_of_re_pos (by simp))
  have k1 := j1.analyticAt
  have k2 := j2.analyticAt
  have k3 := r1.analyticAt
  have k4 := r2.analyticAt
  have k5 := h1.analyticAt
  have k6 := h2.analyticAt
  have k7 := u1.analyticAt
  have k8 := u2.analyticAt
  unfold virtPol
  clear e1 e2 j1 j2 r1 r2 h1 h2 u1 u2
  generalize hJ1 : (fun ε => ∫ q, famJ G 1 0 Pp Pm X qm ε q.1 q.2 ∂virtMu2) = J1 at k1
  generalize hJ2 : (fun ε => ∫ q, famJ G 0 1 Pp Pm X qm ε q.1 q.2 ∂virtMu2) = J2 at k2
  generalize hR1 : (fun ε => ∫ q, famR G 1 0 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = R1 at k3
  generalize hR2 : (fun ε => ∫ q, famR G 0 1 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = R2 at k4
  generalize hS1 : (fun ε => ∫ q, famH G 1 0 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = S1 at k5
  generalize hS2 : (fun ε => ∫ q, famH G 0 1 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = S2 at k6
  generalize hU1 : (fun ε => ∫ q, famU G 1 0 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = U1 at k7
  generalize hU2 : (fun ε => ∫ q, famU G 0 1 Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) = U2 at k8
  rw [congrFun hJ1 0, congrFun hJ2 0, congrFun hU1 0, congrFun hU2 0] at e3
  obtain ⟨H, hH, he⟩ := exists_laurent (Φ := fun ε => N ε * Gamma (1 + ε) * (a ε * (-J1 ε + U1 ε) + b ε * (-J2 ε + U2 ε)) - P ε)
    (Ψ := fun ε => N ε * Gamma (1 + ε) * (a ε * (R1 ε + S1 ε) + b ε * (R2 ε + S2 ε)))
    (((hN.mul g1).mul ((ha.mul (k1.neg.add k7)).add (hb.mul (k2.neg.add k8)))).sub hP)
    ((hN.mul g1).mul ((ha.mul (k3.add k5)).add (hb.mul (k4.add k6))))
  refine ⟨H, hH, fun ε hε => ?_⟩
  have h := he ε hε
  have h0 : N 0 * Gamma (1 + 0) * (a 0 * (-J1 0 + U1 0) + b 0 * (-J2 0 + U2 0)) - P 0 =
      -(N 0 * ∫ q, virtJet G (a 0) (b 0) Pp Pm X qm q.1 q.2 ∂virtMu2) := by
    rw [add_zero, Gamma_one]
    linear_combination N 0 * e3 + hc
  beta_reduce at h
  rw [h0] at h
  rw [← h, congrFun hJ1 ε, congrFun hJ2 ε, congrFun hR1 ε, congrFun hR2 ε, congrFun hS1 ε, congrFun hS2 ε, congrFun hU1 ε, congrFun hU2 ε]
  have hg : Gamma ε = Gamma (1 + ε) / ε := by rw [add_comm, Gamma_add_one _ hε]; field_simp
  rw [hg]
  field_simp
  ring

/-- **[P5.V.1.X6.h84]** [P5.V.1.X6.10] for general exact kinematic data and a general density. -/
theorem virtVal_laurent {nf : ℕ} (K : Kin nf) {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L : ℝ} (hG : StruckDens G M L) (hL : 0 ≤ L)
    (e : ℝ) {μ : ℝ} (hμ : 0 < μ) (hX : 0 < -K.q.plus) (hq : 0 < K.q.minus) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ ε : ℂ, ε ≠ 0 → FR.couplingFactor μ ε 2 * virtVal K (virtC e) G ε -
      CatEarsResidue.poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ * (vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2) *
        outPsi G (-K.q.plus) K.q.minus (struckA K 0) (struckB K 0) 0))) = -jetRes K (virtC e) G / ε + H ε := by
  obtain ⟨a1, a2⟩ := analyticAt_photonSplit K.projectorP K.q K.Q K.i
  have hcf : AnalyticAt ℂ (fun ε => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  have hcf0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  have hpf : AnalyticAt ℂ CatEarsResidue.poleFactor 0 := by
    have h4 : (4 * Real.pi : ℂ) ∈ slitPlane := by
      rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_mem_slitPlane.2 (by positivity)
    unfold CatEarsResidue.poleFactor
    exact (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id h4)).mul
      (DR.analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero_of_re_pos (by simp)))
  have h4 : (4 - 2 * 0 : ℂ) = 4 := by ring
  have hu := virtNrm_uv e
  have hsA : struckA K 0 = (photonSplit 4 K.projectorP K.q K.Q K.i).1 := by unfold struckA; rw [h4, sub_zero, mul_one]
  have hsB : struckB K 0 = (photonSplit 4 K.projectorP K.q K.Q K.i).2 * (K.projectorP.minus : ℂ) ^ 2 := by unfold struckB; rw [h4]
  have hN := analyticAt_virtNrm (virtC e)
  unfold virtVal jetRes
  rw [hsA, hsB]
  generalize hA : (fun ε : ℂ => (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1) = A at a1
  generalize hB : (fun ε : ℂ => (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2) = B at a2
  have hA0 : (photonSplit 4 K.projectorP K.q K.Q K.i).1 = A 0 := by rw [← hA]; beta_reduce; rw [h4]
  have hB0 : (photonSplit 4 K.projectorP K.q K.Q K.i).2 = B 0 := by rw [← hB]; beta_reduce; rw [h4]
  rw [hA0, hB0]
  generalize hO : outPsi G (-K.q.plus) K.q.minus (A 0) (B 0 * (K.projectorP.minus : ℂ) ^ 2) 0 = O
  generalize virtNrm (virtC e) = N at hN hu ⊢
  generalize handbagConst * (4 * Real.pi * (e : ℂ) ^ 2) = c at hu ⊢
  obtain ⟨H, hH, he⟩ := virtPol_laurent hG hL hX hq K.projectorP.plus K.projectorP.minus
    (N := fun ε => FR.couplingFactor μ ε 2 * N ε) (P := fun ε => CatEarsResidue.poleFactor ε * ((Real.pi : ℂ)⁻¹ * (vtxK * (c * O))))
    (hcf.mul hN) a1 a2 (hpf.mul analyticAt_const) (by
      beta_reduce
      rw [hcf0, hO]
      linear_combination O * hu)
  refine ⟨H, hH, fun ε hε => ?_⟩
  have h := he ε hε
  beta_reduce at h
  rw [hcf0, one_mul] at h
  rw [← h, congrFun hA ε, congrFun hB ε]
  ring

/-- **[P5.V.1.X6.10] The exact virtual vertex cut with the UV value of the exact Born graph subtracted.** On every labelling it is
`-R/ε + H(ε)` near `ε = 0`, with `H` analytic at `0` and the residue `R` of [P5.V.1.X6.d47]. The UV pole is gone. -/
theorem virt_cut_sub_uv (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) :
    let R := jetRes (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) (virtC (th.charge f)) (edgeDens th.nf f)
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)),
        ∀ᶠ ε in 𝓝[≠] (0 : ℂ), evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ) ε -
          CatEarsResidue.poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ *
            (vtxK * evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0)) = -R / ε + H ε := by
  intro R
  have hb := born_exact_edge th f ct i x Q μ
  have hval := (virt_cut_value th hξ f ct i hx hQ hμ).2
  have hG := struckDens_edge th.nf f
  have hxN : 0 < xNachtmann (edgeQuarkTarget th.nf f).m x Q := by unfold xNachtmann; positivity
  have hP := (edgeQuarkTarget th.nf f).Pplus_pos
  have hqm : 0 < (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.minus := by
    change 0 < Q ^ 2 / (2 * xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus)
    positivity
  have hX0 : 0 < -(disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.plus := by
    have h : (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ).q.plus =
        -(xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus) := by
      change (photonMom _ _ _ _).plus = _
      simp [photonMom, disKin]
    rw [h, neg_neg]; positivity
  obtain ⟨H, hH, he⟩ := virtVal_laurent (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) hG (by norm_num) (th.charge f) hμ hX0 hqm
  refine ⟨H, hH, fun σV σH => ?_⟩
  filter_upwards [hval σV σH, self_mem_nhdsWithin] with ε hv hε
  rw [hv, hb]
  exact he ε hε

/-- **[P5.V.1.X6.11] What the real cut must give.** If on a labelling the exact real cut is `R/ε + H₁(ε)` near `ε = 0` with the
residue [P5.V.1.X6.d47] and `H₁` continuous at `0`, then [P5.V.1.X4.d9] has a limit. -/
theorem vtxExact_tendsto_of_real (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn)
    {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (Γ₁ : CutGraph th.nf) {H₁ : ℂ → ℂ} (h1 : ContinuousAt H₁ 0)
    (hr : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) Γ₁ i x Q μ) ε =
      jetRes (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) (virtC (th.charge f)) (edgeDens th.nf f) / ε + H₁ ε) :
    ∃ E : ℂ, ∀ (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)),
      Tendsto (vtxExact ct f i Γ₁ ((vertexG f).relabel σV σH) x Q μ) (𝓝[≠] 0) (𝓝 E) := by
  obtain ⟨H, hH, h⟩ := virt_cut_sub_uv th hξ f ct i hx hQ hμ
  refine ⟨H₁ 0 + H 0, fun σV σH => ?_⟩
  refine ((h1.add hH.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [h σV σH, hr] with ε e1 e2
  unfold vtxExact
  rw [add_sub_assoc, e1, e2]
  simp only [Pi.add_apply]
  ring

end DISFact.NonVac
