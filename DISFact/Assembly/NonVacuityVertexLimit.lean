import DISFact.Assembly.NonVacuityVertexRealValue
import DISFact.Assembly.NonVacuityVertexVirtEnd

/-!
# [P5.V.1.X9] First vertex order: the jet poles cancel, and the limit of the exact cuts
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo

set_option maxHeartbeats 1600000

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ}

/-! ### The residues -/

/-- **[P5.V.1.X9.1] The jet pole at fixed `(k⁺, k_T, y)`:** the integrand of the real residue is minus [P5.V.1.X6.d46]. -/
theorem jet_point (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm : ℝ) {X qm : ℝ} {p : LF.Momentum} (hK : 0 < p.1 - X)
    (y : ℝ) : (((2 * (p.1 - X))⁻¹ : ℝ) : ℂ) * polA G (realNum Pp Pm X qm A B 0) X qm p y 0 0 = -virtJet G A B Pp Pm X qm p y := by
  have hS := (realS_jet (x := X) (qm := qm) hK y).1
  rw [(realS_jet (x := X) (qm := qm) hK y).2] at hS
  have hu : polU X qm p 0 = ‖p.2‖ ^ 2 / (2 * (p.1 - X)) - qm := by unfold polU; rw [mul_zero, zero_add]
  have hS' : realS X qm (polPt X p y 0 0) = -((1 - y) * vKap X qm p + y * (2 * X * qm)) := by
    rw [hS]; unfold vKap; rw [hu]; ring
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = ‖p.2‖ ^ 2 / (2 * (p.1 - X)) := ⟨_, rfl⟩
  have hT : ‖p.2‖ ^ 2 = 2 * (p.1 - X) * Km := by rw [hKm]; field_simp
  have hpt : polPt X p y 0 0 = ((1 - y) * (p.1 - X), (1 - y) * Km, p.1 - X, Km, 0) := by
    unfold polPt genPt lcm'
    simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero, sub_zero, zero_add]
    rw [← hKm]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (1 - y) * ‖p.2‖ ^ 2 / (2 * (p.1 - X)) = (1 - y) * Km
    rw [hKm]; ring
  have hn : realNum Pp Pm X qm A B 0 (polPt X p y 0 0) = jetNum A B Pp Pm X qm (p.1 - X) Km (‖p.2‖ ^ 2) y := by
    have hK' : (p.1 : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK.ne'
    rw [hpt, hT]
    unfold realNum jetNum
    simp only [Fin.sum_univ_six, realCoef, realN, lkD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    field_simp
    ring
  unfold polA virtJet vDens
  rw [ite_eq_left hK, hu, hS', hn, ← hKm]
  push_cast
  simp only [mul_inv, inv_neg, div_eq_mul_inv]
  ring

/-- **[P5.V.1.X9.2]** The real residue integral is minus that of the virtual cut. -/
theorem realRes_eq_jet (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) :
    realRes G (realNum Pp Pm X qm A B 0) X qm 0 = -∫ q, virtJet G A B Pp Pm X qm q.1 q.2 ∂virtMu2 := by
  rw [realRes_zero, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  split_ifs with h
  · exact jet_point G A B Pp Pm h q.2
  · unfold virtJet vDens
    rw [ite_eq_right h]; simp

/-- **[P5.V.1.X9.3]** The constants of the two cuts: `genNorm · π = virtNrm` at `ε = 0`. -/
theorem genNorm_virtNrm (C : ℂ) : genNorm C 0 * Real.pi = virtNrm C 0 := by
  have hs : DISFact.DR.sphereArea (1 - 2 * 0) = 2 := by
    have h : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_pos.ne')]; exact exp_ne_zero _
    unfold DISFact.DR.sphereArea
    rw [mul_zero, sub_zero, Gamma_one_half_eq, mul_div_assoc, div_self h, mul_one]
  unfold genNorm virtNrm
  rw [hs, neg_zero, cpow_zero]
  ring

/-- **[P5.V.1.X9.4] The two jet poles cancel:** the residue [P5.V.1.X6.d47] is minus the value at `0` of [P5.V.1.X7.d30]. -/
theorem jetRes_eq (th : QCDTheory) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) (μ : ℝ) :
    jetRes (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) (virtC (th.charge f)) (edgeDens th.nf f) =
      -realJet th.nf f (th.charge f) i x Q 0 := by
  rw [realJet_zero th.nf f (th.charge f) i hx hQ, realRes_eq_jet]
  unfold jetRes
  rw [← genNorm_virtNrm]
  rw [mul_neg, mul_neg, neg_neg, mul_assoc]
  rfl

/-! ### The two cuts as one analytic function -/

/-- **[P5.V.1.X9.d1]** The pole coefficient of [P5.V.1.X6.d41] without `Γ(1+ε)`. -/
noncomputable def virtUJ (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) : ℂ :=
  -(∫ q, famJ G A B Pp Pm X qm ε q.1 q.2 ∂virtMu2) + ∫ q, famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3

/-- **[P5.V.1.X9.d2]** The regular part of [P5.V.1.X6.d41] without `Γ(1+ε)`. -/
noncomputable def virtRH (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) : ℂ :=
  (∫ q, famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3) + ∫ q, famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 ∂virtMu3

/-- **[P5.V.1.X9.5]** [P5.V.1.X6.d41] in terms of the two parts. -/
theorem virtPol_eq (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ) {ε : ℂ} (hε : ε ≠ 0) :
    virtPol G A B Pp Pm X qm ε = Gamma (1 + ε) * (virtUJ G A B Pp Pm X qm ε / ε + virtRH G A B Pp Pm X qm ε) := by
  have hg : Gamma ε = Gamma (1 + ε) / ε := by rw [add_comm, Gamma_add_one _ hε]; field_simp
  unfold virtPol virtUJ virtRH
  rw [hg]
  field_simp
  ring

/-- **[P5.V.1.X9.d3]** The photon weights of the witness at `ε`. -/
noncomputable def vtxW (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ × ℂ :=
  let T := edgeQuarkTarget nf f
  photonSplit (4 - 2 * ε) T.P (photonMom T.Pplus T.m x Q) Q i

/-- **[P5.V.1.X9.d4]** A family linear in the photon weights, for the witness at `ε`. -/
noncomputable def vtxLin (nf : ℕ) (f : Fin nf) (i : StructFn) (x Q : ℝ) (F : (ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) → ℂ → ℂ → ℝ → ℝ →
    ℝ → ℝ → ℂ → ℂ) (ε : ℂ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  (vtxW nf f i x Q ε).1 * F (edgeDens nf f) 1 0 T.P.plus T.P.minus (-q.plus) q.minus ε +
    (vtxW nf f i x Q ε).2 * F (edgeDens nf f) 0 1 T.P.plus T.P.minus (-q.plus) q.minus ε

/-- **[P5.V.1.X9.d5] The coefficient of `1/ε` in both cuts and the UV value,** `Φ(ε)`. It is `0` at `ε = 0`. -/
noncomputable def vtxPhi (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  let T := edgeQuarkTarget nf f
  let q := photonMom T.Pplus T.m x Q
  FR.couplingFactor μ ε 2 * (virtNrm (virtC e) ε * Gamma (1 + ε) * vtxLin nf f i x Q virtUJ ε - realJet nf f e i x Q ε) -
    CatEarsResidue.poleFactor ε * ((Real.pi : ℂ)⁻¹ * (vtxK * (handbagConst * (4 * Real.pi * (e : ℂ) ^ 2) *
      outPsi (edgeDens nf f) (-q.plus) q.minus (vtxW nf f i x Q 0).1 ((vtxW nf f i x Q 0).2 * (T.P.minus : ℂ) ^ 2) 0)))

/-- **[P5.V.1.X9.d6] The part of both cuts without a pole,** `Ψ(ε)`. -/
noncomputable def vtxPsi (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  FR.couplingFactor μ ε 2 * (virtNrm (virtC e) ε * Gamma (1 + ε) * vtxLin nf f i x Q virtRH ε + realReg nf f e i x Q ε)

/-- **[P5.V.1.X9.d7] Both exact cuts minus the UV value as one function,** `(Φ(ε) - Φ(0))/ε + Ψ(ε)`, with the derivative at `0`. -/
noncomputable def vtxFun (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  dslope (vtxPhi nf f e i x Q μ) 0 ε + vtxPsi nf f e i x Q μ ε

/-- **[P5.V.1.X9.d8] The limit `E(Q)`** of [P5.V.1.X4.d9] for the first order: `Φ'(0) + Ψ(0)`. -/
noncomputable def vtxE (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) (x μ Q : ℝ) : ℂ :=
  deriv (vtxPhi nf f e i x Q μ) 0 + vtxPsi nf f e i x Q μ 0

/-- **[P5.V.1.X9.6]** The families of the virtual cut and the weights are analytic at `0`. -/
theorem analyticAt_vtxLin (nf : ℕ) (f : Fin nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    AnalyticAt ℂ (vtxLin nf f i x Q virtUJ) 0 ∧ AnalyticAt ℂ (vtxLin nf f i x Q virtRH) 0 := by
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  obtain ⟨a1, a2⟩ := analyticAt_photonSplit (edgeQuarkTarget nf f).P
    (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i
  have hf : ∀ A B : ℂ, AnalyticAt ℂ (virtUJ (edgeDens nf f) A B (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
        (-(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus)
        (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus) 0 ∧
      AnalyticAt ℂ (virtRH (edgeDens nf f) A B (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
        (-(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus)
        (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus) 0 := fun A B => by
    obtain ⟨⟨_, j1⟩, ⟨_, r1⟩, ⟨_, s1⟩, ⟨_, u1⟩⟩ := dominated_fams (struckDens_edge nf f) (by norm_num) h1 h2 A B
      (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus
    exact ⟨j1.analyticAt.neg.add u1.analyticAt, r1.analyticAt.add s1.analyticAt⟩
  exact ⟨(a1.mul (hf 1 0).1).add (a2.mul (hf 0 1).1), (a1.mul (hf 1 0).2).add (a2.mul (hf 0 1).2)⟩

/-- **[P5.V.1.X9.7]** `Φ` and `Ψ` are analytic at `0`. -/
theorem analyticAt_vtxPhi (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) :
    AnalyticAt ℂ (vtxPhi nf f e i x Q μ) 0 ∧ AnalyticAt ℂ (vtxPsi nf f e i x Q μ) 0 := by
  obtain ⟨l1, l2⟩ := analyticAt_vtxLin nf f i hx hQ
  obtain ⟨r1, r2⟩ := analyticAt_real nf f e i hx hQ
  have hN := analyticAt_virtNrm (virtC e)
  have hcf : AnalyticAt ℂ (fun ε => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 + ε)) 0 := DR.analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero_of_re_pos (by simp))
  have hpf : AnalyticAt ℂ CatEarsResidue.poleFactor 0 := by
    have h4 : (4 * Real.pi : ℂ) ∈ slitPlane := by
      rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_mem_slitPlane.2 (by positivity)
    unfold CatEarsResidue.poleFactor
    exact (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id h4)).mul g1
  exact ⟨(hcf.mul (((hN.mul g1).mul l1).sub r1)).sub (hpf.mul analyticAt_const), hcf.mul (((hN.mul g1).mul l2).add r2)⟩

/-- **[P5.V.1.X9.8] All poles cancel:** `Φ(0) = 0`. -/
theorem vtxPhi_zero (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) (μ : ℝ) :
    vtxPhi nf f e i x Q μ 0 = 0 := by
  obtain ⟨h1, h2⟩ := photon_signs nf f hx hQ
  have hG := struckDens_edge nf f
  have hu := virtNrm_uv e
  have hcf0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  have h4 : (4 - 2 * 0 : ℂ) = 4 := by ring
  have hr := realJet_zero nf f e i hx hQ
  dsimp only at hr
  rw [realRes_eq_jet, ← mul_assoc, genNorm_virtNrm] at hr
  unfold vtxPhi vtxLin
  dsimp only
  rw [hcf0, one_mul, hr, add_zero, Gamma_one, mul_one]
  have hW : vtxW nf f i x Q 0 = photonSplit 4 (edgeQuarkTarget nf f).P
    (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i := by unfold vtxW; dsimp only; rw [h4]
  rw [hW]
  generalize photonSplit 4 (edgeQuarkTarget nf f).P
    (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i = W
  generalize -(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus = X at h1 ⊢
  generalize (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus = qm at h2 ⊢
  generalize (edgeQuarkTarget nf f).P.plus = Pp
  generalize (edgeQuarkTarget nf f).P.minus = Pm
  obtain ⟨⟨_, j1⟩, -, -, ⟨_, u1⟩⟩ := dominated_fams hG (by norm_num) h1 h2 1 0 Pp Pm
  obtain ⟨⟨_, j2⟩, -, -, ⟨_, u2⟩⟩ := dominated_fams hG (by norm_num) h1 h2 0 1 Pp Pm
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 8) := Metric.mem_ball_self (by norm_num)
  have e1 := integral_lin (A := W.1) (B := W.2) (j1.integrable hb0) (j2.integrable hb0)
    fun q => (fams_lin (edgeDens nf f) W.1 W.2 Pp Pm X qm 0 q.1 q.2 0).1
  have e2 := integral_lin (A := W.1) (B := W.2) (u1.integrable hb0) (u2.integrable hb0)
    fun q => (fams_lin (edgeDens nf f) W.1 W.2 Pp Pm X qm 0 q.1 q.2.1 q.2.2).2.2.2
  have e3 := integral_poles W.1 W.2 Pp Pm hG (by norm_num) h1 h2
  rw [integral_born, e1, e2] at e3
  unfold virtUJ
  generalize outPsi (edgeDens nf f) X qm W.1 (W.2 * (Pm : ℂ) ^ 2) 0 = O at e3 ⊢
  linear_combination virtNrm (virtC e) 0 * e3 + O * hu

/-- **[P5.V.1.X9.9] Both exact cuts of the first vertex order minus the UV value of the exact Born graph,** near `ε = 0` on every
labelling: the function [P5.V.1.X9.d7]. -/
theorem vtxExact_eq (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), vtxExact ct f i ((outerLeftG f).relabel σV σH) ((vertexG f).relabel σV σH) x Q μ ε =
      vtxFun th.nf f (th.charge f) i x Q μ ε := by
  have hb := born_exact_edge th f ct i x Q μ
  have h4 : (4 - 2 * 0 : ℂ) = 4 := by ring
  have hB : evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0 =
      handbagConst * (4 * Real.pi * (th.charge f : ℂ) ^ 2) * outPsi (edgeDens th.nf f)
        (-(photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).plus)
        (photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).minus (vtxW th.nf f i x Q 0).1
        ((vtxW th.nf f i x Q 0).2 * ((edgeQuarkTarget th.nf f).P.minus : ℂ) ^ 2) 0 := by
    rw [hb]
    unfold struckA struckB
    rw [sub_zero, mul_one]
    rfl
  filter_upwards [real_exact_value th f ct i hx hQ hμ σV σH, (virt_cut_value th hξ f ct i hx hQ hμ).2 σV σH, self_mem_nhdsWithin]
    with ε h1 h2 hε
  have hε0 : ε ≠ 0 := hε
  have hv : virtVal (disKin th ct (edgeQuarkTarget th.nf f) i x Q μ) (virtC (th.charge f)) (edgeDens th.nf f) ε =
      virtNrm (virtC (th.charge f)) ε * vtxLin th.nf f i x Q virtPol ε := rfl
  have hl : vtxLin th.nf f i x Q virtPol ε = Gamma (1 + ε) * (vtxLin th.nf f i x Q virtUJ ε / ε + vtxLin th.nf f i x Q virtRH ε) := by
    unfold vtxLin
    dsimp only
    rw [virtPol_eq _ _ _ _ _ _ _ hε0, virtPol_eq _ _ _ _ _ _ _ hε0]
    ring
  unfold vtxExact vtxFun
  rw [h1, h2, hB, hv, hl, dslope_of_ne _ hε0, slope_def_field, vtxPhi_zero th.nf f (th.charge f) i hx hQ μ]
  unfold vtxPhi vtxPsi
  dsimp only
  field_simp
  ring

/-- **[P5.V.1.X9.10] The limit of the exact cuts of the first vertex order** at every `Q > 0`, on every labelling. -/
theorem vtxExact_tendsto (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ct : CounterTerms th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    Tendsto (vtxExact ct f i ((outerLeftG f).relabel σV σH) ((vertexG f).relabel σV σH) x Q μ) (𝓝[≠] 0)
      (𝓝 (vtxE th.nf f (th.charge f) i x μ Q)) := by
  obtain ⟨⟨p, hp⟩, a2⟩ := analyticAt_vtxPhi th.nf f (th.charge f) i hx hQ hμ
  have hF : AnalyticAt ℂ (vtxFun th.nf f (th.charge f) i x Q μ) 0 := hp.dslope_fslope.analyticAt.add a2
  have h0 : vtxFun th.nf f (th.charge f) i x Q μ 0 = vtxE th.nf f (th.charge f) i x μ Q := by
    unfold vtxFun vtxE; rw [dslope_same]
  rw [← h0]
  refine (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [vtxExact_eq th hξ f ct i hx hQ hμ σV σH] with ε h using h.symm

end DISFact.NonVac
