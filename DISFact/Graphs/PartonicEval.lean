import DISFact.Graphs.GraphExpr
import DISFact.Graphs.SelfEnergy

/-!
# External-state kinematics for the partonic graph values

B41 uses a point constraint on the routed external momentum. This module proves the
constraint elimination and the Born endpoint normalization, and treats the on-shell
quark self-energy separately. B42 records the remaining graph-evaluator dependencies.
-/

namespace DISFact.PartonicEval

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.37.E1]** Incoming massless parton with no transverse momentum. -/
def momentum (Pplus : ℝ) : LC := ⟨Pplus, 0, 0⟩

/-- **[G.37.E2]** The external momentum is on shell. -/
theorem momentum_sq (Pplus : ℝ) : LC.dot (momentum Pplus) (momentum Pplus) = 0 := by
  simp [momentum, LC.dot]

/-- **[G.37.E3]** Eliminate loop coordinate `j` using the point constraint
`lineMomentum R q h = p`. The other coordinates stay at `L`. The caller supplies
the outgoing sign of the external momentum when choosing `p`. -/
noncomputable def pinExternal (R : MomentumRouting Γ) (q p : LC) (h : Fin Γ.g.nH)
    (j : Fin Γ.g.loops) (L : FullLoop Γ) : FullLoop Γ :=
  let rest := lineMomentum R q h (Function.update L j ⟨0, 0, 0⟩)
  let c : ℝ := R.loopCoeff h j
  Function.update L j ⟨(p.plus - rest.plus) / c, (p.minus - rest.minus) / c,
    c⁻¹ • (p.perp - rest.perp)⟩

/-- **[G.37.E4]** The eliminated coordinate enforces the given momentum on the
specified external half-edge when its routing coefficient is nonzero. -/
theorem lineMomentum_pinExternal (R : MomentumRouting Γ) (q p : LC) (h : Fin Γ.g.nH)
    (j : Fin Γ.g.loops) (L : FullLoop Γ) (hc : R.loopCoeff h j ≠ 0) :
    lineMomentum R q h (pinExternal R q p h j L) = p := by
  classical
  have hc' : (R.loopCoeff h j : ℝ) ≠ 0 := by exact_mod_cast hc
  have splitWeighted {M : Type} [AddCommMonoid M] (f : Fin Γ.g.loops → LC → M) (v : LC) :
      (∑ k, f k (Function.update L j v k)) =
        (∑ k ∈ Finset.univ.erase j, f k (L k)) + f j v := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk =>
      congrArg (f k) (Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _)
  cases p
  simp only [pinExternal, lineMomentum, lcAdd, lcZsmul, zlin, LC.mk.injEq]
  simp only [splitWeighted (fun k v => (R.loopCoeff h k : ℝ) * v.plus),
    splitWeighted (fun k v => (R.loopCoeff h k : ℝ) * v.minus),
    splitWeighted (fun k v => (R.loopCoeff h k : ℝ) • v.perp), mul_zero, smul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hc']
    ring
  · rw [mul_div_cancel₀ _ hc']
    ring
  · rw [smul_smul, mul_inv_cancel₀ hc', one_smul]
    abel

/-- **[G.37.E5]** The spin and colour average of a massless quark or antiquark:
`p̸/2` times the fundamental colour delta divided by three. Spin indices here
are in matrix order so the chain contraction is a trace. -/
noncomputable def quarkDensity (Pplus : ℝ) (r s : Fin 4) (c c' : Fin 3) : ℂ :=
  if c = c' then DiracModel4.slashM (cvec (momentum Pplus)) r s / 6 else 0

/-- **[G.37.E6]** Massless DIS kinematics in the frame of Q9. The last
one-particle cut has invariant mass squared `Q² (1 − z) / z`. -/
theorem bornCutSq (Pplus Q z : ℝ) (hP : Pplus ≠ 0) (hz : z ≠ 0) :
    LC.dot (lcAdd (momentum Pplus) (photonMom Pplus 0 z Q))
      (lcAdd (momentum Pplus) (photonMom Pplus 0 z Q)) = Q ^ 2 * (1 - z) / z := by
  have hx : xNachtmann 0 z Q = z := by norm_num [xNachtmann]
  simp [photonMom, hx, momentum, lcAdd, LC.dot]
  field_simp
  ring

/-- **[G.37.E7]** Single-particle DIS cut at the Born endpoint. The spin averaged
trace projected at `z = 1` gives `Q²` for F₁ and `2Q²` for F₂. The cut
and hadronic tensor factors give `2π/(4π)` and the endpoint Jacobian is
`1/Q²` from [G.37.E6]. At tree level these factors can be evaluated at unit
`Q` since their product is scale independent. -/
noncomputable def disTree (th : QCDTheory) (a : Parton th.nf) (Γ : CutGraph th.nf)
    (i : StructFn) : CoeffFn :=
  open Classical in
  if Γ.IsDIS ∧ partonicTreeLegs Γ a then
    match a with
    | .quark f | .antiquark f =>
      partonicTreeDelta Γ ((th.charge f : ℂ) ^ 2 * ((if i = .F1 then 1 else 2) / 2))
    | .gluon => 0
  else 0

/-- **[G.37.E8]** The single-cut DIS value agrees with the existing tree branch. -/
theorem disTree_eq (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ)
    (h : Γ.g.gPower = 0) :
    disTree th a Γ i = partonicDISValue th D ct a Γ i Q μ ε := by
  classical
  unfold disTree partonicDISValue
  simp only [h, ite_true]
  by_cases hlegs : Γ.IsDIS ∧ partonicTreeLegs Γ a
  · cases a <;> cases i <;> norm_num [hlegs]
  · simp [hlegs]

/-- **[G.37.E9]** The PDF tree cut is the measurement `δ(P⁺ − zP⁺)`. The
projected and averaged tree matrix element is `P⁺`, cancelling the Jacobian
`1/P⁺` for either quarks or gluons. -/
noncomputable def pdfTree (a b : Parton nf) (Γ : CutGraph nf) (Pplus : ℝ) : CoeffFn :=
  open Classical in
  if a = b ∧ Γ.IsPDF b ∧ partonicTreeLegs Γ a then
    partonicTreeDelta Γ ((Pplus : ℂ) / Pplus)
  else 0

/-- **[G.37.E10]** The tree PDF measurement agrees with the existing endpoint
term for any positive incoming plus momentum. -/
theorem pdfTree_eq (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (Pplus μ : ℝ) (ε : ℂ)
    (hP : 0 < Pplus) (h : Γ.g.gPower = 0) :
    pdfTree a b Γ Pplus = partonicPDFValue th D ct a b Γ μ ε := by
  classical
  have hP' : (Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  simp [pdfTree, partonicPDFValue, h, hP']

/-- **[G.37.E11]** The on-shell quark self-energy's reduced radial integrand
is a pure power. Its radial continuation vanishes pointwise by [P0c]. -/
theorem seIntegrand_onShell (ε : ℂ) (x : ℝ) : seIntegrand radialDimReg 0 ε x = 0 := by
  have hprofile : Set.EqOn (fun r : ℝ => (r : ℂ) ^ (-2 : ℂ))
      (DR.propagatorIntegrandC 0 0 0 1 0) (Set.Ioi 0) := by
    intro r hr
    rw [← DR.propagatorIntegrandC_zero_eqOn 0 1 hr]
    rw [DR.propagatorRadialC, Complex.cpow_zero, one_mul, add_zero, DR.sq_cpow_ofReal hr.le]
    norm_num
  have hrad : DR.radialDRAny (DR.propagatorIntegrandC 0 0 0 1 0) = 0 := by
    funext s
    rw [← DR.radialDRAny_congr hprofile, DR.radialDRAny_eq (DR.scalelessAdmissible (-2)),
      DR.radialDR_scaleless]
    rfl
  have han (s : ℂ) :
      AnalyticAt ℂ (fun s => DR.sphereArea s *
        DR.radialDRAny (DR.propagatorIntegrandC 0 0 0 1 0) s) s := by
    simp [hrad, analyticAt_const]
  simp [seIntegrand, DR.radialDimReg_zero_apply _ (han (FR.transverseDim ε)), hrad]

/-- **[G.37.E12]** At `p² = 0` the one-loop quark self-energy in radial
dimensional regularization is entirely the counterterm. -/
theorem quarkSelfEnergy_onShell (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (μ : ℝ) (ε : ℂ) :
    quarkSelfEnergy th radialDimReg ct f 0 μ ε = -ct (.ctQuark f 1) ε := by
  have hzero : seIntegrand radialDimReg 0 ε = fun _ => 0 := funext (seIntegrand_onShell ε)
  have h : DR.endpointDR (seIntegrand radialDimReg 0) 1 ε = 0 := by
    rw [DR.endpointDR, hzero]
    unfold DR.endpointRegAny
    split
    · rw [DR.endpointReg_eq_integral _ (by norm_num) (by simp), intervalIntegral.integral_zero]
    · rfl
  simp [quarkSelfEnergy, h, FR.ctQuarkSigma]

/-- **[G.37.E13]** Q-G1's order-two factor for one external quark, antiquark or
gluon leg. This multiplies the lower-order matrix element on that leg. -/
noncomputable def externalFieldFactor (ct : CounterTerms nf) (a : Parton nf) (ε : ℂ) : ℂ :=
  match a with
  | .quark f | .antiquark f => -ct (.ctQuark f 1) ε / 2
  | .gluon => -ct (.ctGluon 1) ε / 2

/-- **[G.37.E14]** For an external quark, the Q-G1 factor agrees with half
the on-shell renormalized quark self-energy. -/
theorem externalFieldFactor_quark (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (μ : ℝ) (ε : ℂ) :
    externalFieldFactor ct (.quark f) ε = quarkSelfEnergy th radialDimReg ct f 0 μ ε / 2 := by
  rw [quarkSelfEnergy_onShell]
  rfl

/-- **[G.37.E15]** Gluon spin and colour density in the shared numerator representation.
The transverse polarization sum is `−g + n n̄ + n̄ n` for the collinear incoming
momentum, averaged over `d − 2` polarizations and eight adjoint colours. -/
noncomputable def gluonDensity (d : ℂ) (c c' : Model.SM.Adj) :
    List (ℂ × GEnd × GEnd) :=
  if c = c' then
    let weight := (8 * (d - 2))⁻¹
    let n : GEnd := .lin [(1, [.vec (cvec wilsonDir)])]
    let nb : GEnd := .lin [(1, [.vec (cvec (momentum 1))])]
    [(-weight, .label, .label), (weight, n, nb), (weight, nb, n)]
  else []

end DISFact.PartonicEval
