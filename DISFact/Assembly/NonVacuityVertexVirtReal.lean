import DISFact.Assembly.NonVacuityVertexVirtHolo
import DISFact.Assembly.NonVacuityVertexVirtLines
import DISFact.Assembly.NonVacuityVertexVirtGraph
import DISFact.Assembly.NonVacuityStruckReal
import DISFact.Assembly.NonVacuityLadderValue

/-!
# [P5.V.1.X6.8] The value of the exact virtual vertex cut for the witness near `ε = 0`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo

set_option maxHeartbeats 1600000

/-! ### Linearity in the two photon modes -/

/-- **[P5.V.1.X6.h60]** The numerators are linear in the two photon modes. -/
theorem virtQ_lin (A B ε : ℂ) (Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ : ℝ) :
    (∀ t, virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t =
      A * virtQ 1 0 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t + B * virtQ 0 1 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t) ∧
    (virtQ2 A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ =
      A * virtQ2 1 0 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ + B * virtQ2 0 1 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁) ∧
    ∀ t, virtW A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t =
      A * virtW 1 0 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t + B * virtW 0 1 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ e₂ b₂ t := by
  have hF : ∀ t S M : ℂ, virtF A B ε Pp Pm p km Kp Km T lp t S M =
      A * virtF 1 0 ε Pp Pm p km Kp Km T lp t S M + B * virtF 0 1 ε Pp Pm p km Kp Km T lp t S M := fun t S M => by
    unfold virtF; ring
  have hF2 : virtF2 A B ε Pp Pm Kp Km = A * virtF2 1 0 ε Pp Pm Kp Km + B * virtF2 0 1 ε Pp Pm Kp Km := by unfold virtF2; ring
  have hG : ∀ t M : ℂ, virtG A B ε Pp Pm p km Kp Km T lp h s₀ s₁ t M =
      A * virtG 1 0 ε Pp Pm p km Kp Km T lp h s₀ s₁ t M + B * virtG 0 1 ε Pp Pm p km Kp Km T lp h s₀ s₁ t M := fun t M => hF _ _ _
  have hQ : ∀ t : ℂ, virtQ A B ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t =
      A * virtQ 1 0 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t + B * virtQ 0 1 ε Pp Pm p km Kp Km T lp h s₀ s₁ e₁ b₁ t := fun t => hG _ _
  refine ⟨hQ, ?_, fun t => ?_⟩
  · unfold virtQ2
    rw [hQ 1, hQ (-1), hQ 0]; ring
  · unfold virtW
    rw [hG t 1, hG t 0, hF2]; ring

section Lin

variable (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) (m : LF.Momentum) (y τ : ℝ)

/-- **[P5.V.1.X6.h61]** The four families are linear in the two photon modes. -/
theorem fams_lin :
    famJ G A B Pp Pm X qm ε m y = A * famJ G 1 0 Pp Pm X qm ε m y + B * famJ G 0 1 Pp Pm X qm ε m y ∧
    famR G A B Pp Pm X qm ε m y τ = A * famR G 1 0 Pp Pm X qm ε m y τ + B * famR G 0 1 Pp Pm X qm ε m y τ ∧
    famH G A B Pp Pm X qm ε m y τ = A * famH G 1 0 Pp Pm X qm ε m y τ + B * famH G 0 1 Pp Pm X qm ε m y τ ∧
    famU G A B Pp Pm X qm ε m y τ = A * famU G 1 0 Pp Pm X qm ε m y τ + B * famU G 0 1 Pp Pm X qm ε m y τ := by
  have hL : ∀ p i Km T y t, virtNL A B Pp Pm X qm ε p i Km T y t =
      A * virtNL 1 0 Pp Pm X qm ε p i Km T y t + B * virtNL 0 1 Pp Pm X qm ε p i Km T y t := fun p i Km T y t =>
    (virtQ_lin A B ε _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0).1 t
  have hL2 : ∀ p i Km T y, virtNL2 A B Pp Pm X qm ε p i Km T y =
      A * virtNL2 1 0 Pp Pm X qm ε p i Km T y + B * virtNL2 0 1 Pp Pm X qm ε p i Km T y := fun p i Km T y =>
    (virtQ_lin A B ε _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0).2.1
  have hH : ∀ p i Km T y t, virtNH A B Pp Pm X qm ε p i Km T y t =
      A * virtNH 1 0 Pp Pm X qm ε p i Km T y t + B * virtNH 0 1 Pp Pm X qm ε p i Km T y t := fun p i Km T y t =>
    (virtQ_lin A B ε _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0).1 t
  have hH2 : ∀ p i Km T y, virtNH2 A B Pp Pm X qm ε p i Km T y =
      A * virtNH2 1 0 Pp Pm X qm ε p i Km T y + B * virtNH2 0 1 Pp Pm X qm ε p i Km T y := fun p i Km T y =>
    (virtQ_lin A B ε _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0).2.1
  have hW : ∀ p i Km T y, virtWH A B Pp Pm X qm ε p i Km T y =
      A * virtWH 1 0 Pp Pm X qm ε p i Km T y + B * virtWH 0 1 Pp Pm X qm ε p i Km T y := fun p i Km T y =>
    (virtQ_lin A B ε _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold famJ; rw [hL]; ring
  · unfold famR; rw [hL _ _ _ _ _ (((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ), hL _ _ _ _ _ ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)]; ring
  · unfold famH; rw [hH]; ring
  · unfold famU; rw [hL2, hH2, hW]; ring

end Lin

/-- **[P5.V.1.X6.h62]** Linearity under the integral. -/
theorem integral_lin {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℂ} {A B : ℂ} (hg : Integrable g μ) (hh : Integrable h μ)
    (e : ∀ q, f q = A * g q + B * h q) : ∫ q, f q ∂μ = A * (∫ q, g q ∂μ) + B * ∫ q, h q ∂μ := by
  simp only [e]
  rw [integral_add (hg.const_mul A) (hh.const_mul B), integral_const_mul, integral_const_mul]

/-- **[P5.V.1.X6.h63]** The value [P5.V.1.X6.d41] is linear in the two photon modes. -/
theorem virtPol_lin {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ} (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X)
    (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ} (hε : ‖ε‖ < 1 / 8) :
    virtPol G A B Pp Pm X qm ε = A * virtPol G 1 0 Pp Pm X qm ε + B * virtPol G 0 1 Pp Pm X qm ε := by
  have hb : ε ∈ Metric.ball (0 : ℂ) (1 / 8) := mem_ball_zero_iff.2 hε
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩⟩ := dominated_fams hG hL hX hq 1 0 Pp Pm
  obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩, ⟨_, b4⟩⟩ := dominated_fams hG hL hX hq 0 1 Pp Pm
  unfold virtPol
  rw [integral_lin (A := A) (B := B) (a1.integrable hb) (b1.integrable hb) fun q => (fams_lin G A B Pp Pm X qm ε q.1 q.2 0).1,
    integral_lin (A := A) (B := B) (a2.integrable hb) (b2.integrable hb) fun q => (fams_lin G A B Pp Pm X qm ε q.1 q.2.1 q.2.2).2.1,
    integral_lin (A := A) (B := B) (a3.integrable hb) (b3.integrable hb) fun q => (fams_lin G A B Pp Pm X qm ε q.1 q.2.1 q.2.2).2.2.1,
    integral_lin (A := A) (B := B) (a4.integrable hb) (b4.integrable hb) fun q => (fams_lin G A B Pp Pm X qm ε q.1 q.2.1 q.2.2).2.2.2]
  ring

/-! ### The value -/

/-- **[P5.V.1.X6.d42]** The prefactor of the virtual cut. -/
noncomputable def virtNrm (C ε : ℂ) : ℂ := loopNorm ε * Real.pi * (2 * Real.pi * C) * ((Real.pi : ℂ) ^ (-ε) * Real.pi)

/-- **[P5.V.1.X6.h64]** The prefactor is analytic at `0`. -/
theorem analyticAt_virtNrm (C : ℂ) : AnalyticAt ℂ (virtNrm C) 0 := by
  have hpi : (Real.pi : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 Real.pi_pos
  have h2pi : (2 * Real.pi : ℂ) ∈ slitPlane := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_mem_slitPlane.2 (by positivity)
  unfold virtNrm loopNorm
  have c1 : AnalyticAt ℂ (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) 0 := analyticAt_const.cpow (by fun_prop) h2pi
  have c2 : AnalyticAt ℂ (fun ε : ℂ => (Real.pi : ℂ) ^ (-ε)) 0 := analyticAt_const.cpow (by fun_prop) hpi
  exact (((analyticAt_const.mul c1).mul analyticAt_const).mul analyticAt_const).mul (c2.mul analyticAt_const)

/-- **[P5.V.1.X6.d43]** The value of the exact virtual cut with its prefactor and both photon modes. -/
noncomputable def virtVal {nf : ℕ} (K : Kin nf) (C : ℂ) (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (ε : ℂ) : ℂ :=
  virtNrm C ε * ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 *
      virtPol G 1 0 K.projectorP.plus K.projectorP.minus (-K.q.plus) K.q.minus ε +
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 *
      virtPol G 0 1 K.projectorP.plus K.projectorP.minus (-K.q.plus) K.q.minus ε)

/-- **[P5.V.1.X6.8] The exact virtual vertex cut for the witness at `ε ≠ 0`.** On every labelling the value [GE.15] is
`μ^{2ε}` times [P5.V.1.X6.d43] near `ε = 0`. That function is meromorphic at `0`. Its poles are explicit: `-1/ε` times the
integral of the jet coefficient [P5.V.1.X6.d34] and `Γ(ε)` times the integral of the UV coefficient [P5.V.1.X6.d37]. -/
theorem virt_cut_value (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) :
    let J := virtVal (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) (virtC (th.charge f)) (edgeDens th.nf f)
    MeromorphicAt J 0 ∧
      ∀ (σV : Equiv.Perm (Fin (vertexG f).g.nV)) (σH : Equiv.Perm (Fin (vertexG f).g.nH)),
        evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ) =ᶠ[𝓝[≠] 0]
          fun ε => FR.couplingFactor μ ε 2 * J ε := by
  intro J
  set K := disKin th ct (edgeQuarkTarget th.nf f) i x Q μ with hKd
  have hG := struckDens_edge th.nf f
  have hxN : 0 < xNachtmann (edgeQuarkTarget th.nf f).m x Q := by unfold xNachtmann; positivity
  have hP := (edgeQuarkTarget th.nf f).Pplus_pos
  have hqm : 0 < K.q.minus := by
    change 0 < Q ^ 2 / (2 * xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus)
    positivity
  have hX0 : 0 < -K.q.plus := by
    have h : K.q.plus = -(xNachtmann (edgeQuarkTarget th.nf f).m x Q * (edgeQuarkTarget th.nf f).Pplus) := by
      change (photonMom _ _ _ _).plus = _
      simp [photonMom, hKd, disKin]
    rw [h, neg_neg]; positivity
  obtain ⟨a1, a2⟩ := analyticAt_photonSplit K.projectorP K.q K.Q K.i
  have hJ : MeromorphicAt J 0 :=
    (analyticAt_virtNrm _).meromorphicAt.mul
      ((a1.meromorphicAt.mul (meromorphicAt_virtPol hG (by norm_num) hX0 hqm 1 0 _ _)).add
        (a2.meromorphicAt.mul (meromorphicAt_virtPol hG (by norm_num) hX0 hqm 0 1 _ _)))
  refine ⟨hJ, fun σV σH => ?_⟩
  obtain ⟨t, k, j, a, s, h1, h2, h3, hpct, hons, hshape, F⟩ := exists_virtForm hξ ct (edgeQuarkTarget th.nf f)
    (gammaTarget_edge th.nf f) i x Q μ σV σH
  have hperp : K.projectorP.perp = 0 := rfl
  have hv : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), Tendsto (fun η : ℝ => ∫ b,
      hardValueOne radialDimReg t j (Pi.single j 1) b η ε ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (J ε)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num))] with ε hε hb
    have hε : ε.re < 0 := hε
    have hb : ‖ε‖ < 1 / 8 := mem_ball_zero_iff.1 hb
    have h0 : ε ≠ 0 := fun h => by simp [h] at hε
    set A := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 with hA
    set B := (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 with hB
    have hT := ((tendsto_virtOuter hG (by norm_num) hX0 hqm A B K.projectorP.plus K.projectorP.minus hb.le hε).1).const_mul
      (virtNrm (virtC (th.charge f)) ε)
    rw [integral_virtFam hG (by norm_num) hX0 hqm A B _ _ hb hε, virtPol_lin hG (by norm_num) hX0 hqm A B _ _ hb] at hT
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    let W : LF.Momentum → ℂ := fun m => virtNrm (virtC (th.charge f)) ε * if 0 < m.1 - -K.q.plus then
      edgeDens th.nf f m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - -K.q.plus)) - K.q.minus) m.2 * ((((m.1 - -K.q.plus)⁻¹ : ℝ) : ℂ) *
        virtHard A B ε K.projectorP.plus K.projectorP.minus (-K.q.plus) K.q.minus m.1 (‖m.2‖ ^ 2) η) else 0
    have e1 := integral_one_loop t F.pdf F.one.ne F.one.all
      (fun b => hardValueOne radialDimReg t j (Pi.single j 1) b η ε) (fun p => W ((a : ℝ) • p)) (fun z => by
        rw [F.hardValueOne_eq F.virtLines hperp z hη h0 (by linarith) (p := ((a : ℝ) • z ⟨k, F.one.ne⟩).1) (X := -K.q.plus)
          (kT := ((a : ℝ) • z ⟨k, F.one.ne⟩).2) rfl rfl (neg_neg _).symm hX0]
        generalize (a : ℝ) • z ⟨k, F.one.ne⟩ = m
        simp only [W]
        split_ifs with hK
        · have hc : LF.cutFactor (m.1 - -K.q.plus) = Real.pi * (m.1 - -K.q.plus)⁻¹ := by
            unfold LF.cutFactor; rw [ite_eq_left hK, div_eq_mul_inv]
          unfold virtCom virtNrm edgeDens
          rw [hc, ofReal_mul]; ring
        · rw [mul_zero])
    exact ((e1.trans (integral_sign_smul F.ha W)).trans (integral_const_mul _ _)).symm
  have hT := (termEvalD_eventuallyEq_of_one radialDimReg t hpct hons hshape (by rw [h2]; exact hμ)
    ((MeromorphicAt.const (1 : ℂ) 0).congr (Eventually.of_forall fun ε => (h3 ε).symm)) hJ hv).2
  have hc : ∀ ε, FR.couplingFactor μ ε (((vertexG f).relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := (vertexG f).relabel σV σH)) = FR.couplingFactor μ ε 2 := fun ε => by
    rw [couplingFactor_relabel]; rfl
  rw [h1]
  filter_upwards [hT] with ε hε
  rw [evalD_single, one_smul, hε, h3, h2, one_mul]
  exact congrArg (· * J ε) (hc ε)

end DISFact.NonVac
