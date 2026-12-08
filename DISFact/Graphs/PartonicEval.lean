import DISFact.Graphs.GraphExpr
import DISFact.Graphs.SelfEnergy
import DISFact.DimReg.Sphere

/-!
# External-state kinematics for the partonic graph values

B41 uses a point constraint on the routed external momentum. This module proves the
constraint elimination and the Born endpoint normalization, and treats the on-shell
quark self-energy separately. The cut kernels preserve the endpoint delta or the
transverse sphere after the external momentum has been pinned.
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

/-- **[G.37.E9]** The PDF tree cut is the measurement `δ(P⁺ − zP⁺)`. The
projected and averaged tree matrix element is `P⁺`, cancelling the Jacobian
`1/P⁺` for either quarks or gluons. -/
noncomputable def pdfTree (a b : Parton nf) (Γ : CutGraph nf) (Pplus : ℝ) : CoeffFn :=
  open Classical in
  if a = b ∧ Γ.IsPDF b ∧ partonicTreeLegs Γ a then
    partonicTreeDelta Γ ((Pplus : ℂ) / Pplus)
  else 0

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

/-- **[G.37.E16]** The residual one-particle DIS cut, with the hadronic-tensor
factor left in the numerator. Changing variables from the mass squared in
[G.37.E6] to `z` gives the endpoint Jacobian `1/Q²`. -/
noncomputable def oneParticleCut (Q : ℝ) (endpointNumerator : ℂ) : CoeffFn :=
  ⟨(2 * Real.pi : ℂ) * endpointNumerator / (Q : ℂ) ^ 2, 0, 0⟩

/-- **[G.37.E17]** Residual two-particle DIS phase space after eliminating the
external momentum. Use the first cut to solve for its minus component and
the second cut to fix the transverse radius. In the fraction `y` of the
total outgoing plus momentum, the Jacobians of the two mass shells and the
change of plus variable combine to `1/2` before the two cut factors of `2π`.
The input `F ε y ρ` is the numerator and uncut propagator product in the
`r = 0` split, including any tensor projector. The hard-loop measure
`(2π)^{-d}` is external to this kernel. -/
noncomputable def twoParticleCut (Q z : ℝ) (F : ℂ → ℝ → ℝ → ℂ) (ε : ℂ) : ℂ :=
  if 0 < Q ∧ 0 < z ∧ z < 1 then
    (2 * (Real.pi : ℂ) ^ 2) *
      DR.endpointDR (fun ε' y => DR.sphereIntegral (FR.transverseDim ε')
        (Q ^ 2 * (1 - z) / z * (y * (1 - y))) (F ε' y)) 1 ε
  else 0

/-- **[G.37.E18]** Find the single closed quark cycle of a photon–gluon fusion
graph. Start at the least outgoing quark half-edge so the trace is counted
once. The returned list puts the starting edge last so the closed product
can include each propagator and its vertex once. -/
def fusionCycle (Γ : CutGraph nf) : Option (List (Fin Γ.g.nH)) := do
  let start ← (List.finRange Γ.g.nH).find? fun h =>
    match Γ.g.field h with
    | .quark _ => true
    | _ => false
  let cycle := (walkQuark (Γ := Γ) Γ.g.nH start).takeWhile (· != start)
  let edges := start :: cycle
  if nextQuark (Γ := Γ) (edges.getLast (by simp [edges])) == some start &&
      (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target ||
        (edges.any fun h => Γ.g.vtx h == v) &&
          (match Γ.g.kind v with | .qqg _ | .current _ => true | _ => false)) then
    some (cycle ++ [start])
  else none

/-- **[G.37.E19]** Lorentz factor of an external gluon at one end of the shared
polarization tensor. The label `nH + 1` is distinct from the photon label
`nH` and the labels of internal lines. -/
def fusionEnd (Γ : CutGraph nf) : GEnd → GEnd
  | .label => .lin [(1, [.idx (Γ.g.nH + 1)])]
  | .lin ts => .lin ts

/-- **[G.37.E20]** Contract the closed fusion chain with the external gluon
density and the photon projector. The two supplied target half-edges carry
the external gluons. Use the collinear `r = 0` split, with external momentum
already pinned and photon momentum matching that of `t`. After contracting
the two projectors the trace is a transverse scalar, so the radius can be
represented along the first physical transverse axis. This keeps all powers
of the radius, including the quartic terms in the four quark propagators. -/
noncomputable def fusionPreIntegrand (t : Term Γ) (H : HardSplit Γ) (P q : LC)
    (hL hR : Fin Γ.g.nH) (η : ℝ) (d : ℂ) : ℂ :=
  open Classical in
  match fusionCycle Γ with
  | none => 0
  | some cycle =>
    let l := Γ.g.pair hL
    let r := Γ.g.pair hR
    let axis : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.sqrt (-H.lsq))
    let radial : HardSplit Γ := ⟨0, fun j =>
      ⟨(H.loops j).plus, (H.loops j).minus, (H.dir j : ℝ) • axis⟩, 0, false⟩
    let projected (pm : PhotonMode) (left right : GEnd) : ℂ :=
      let choices : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :=
        [(l, (1, fusionEnd Γ left, fusionEnd Γ left)),
        (r, (1, fusionEnd Γ right, fusionEnd Γ right))]
      let flat := (cycle.reverse.flatMap fun h =>
        let vertex := vertexLineD t .metric choices (Γ.g.vtx h)
        let vertex := match pm with
          | .metric => vertex
          | .momenta => vertex.map fun (c, atoms) =>
            (c, atoms.map fun
              | .idx j => if j = Γ.g.nH then .vec (cvec P) else .idx j
              | a => a)
        [quarkLineD t radial η h, vertex]).foldr fmul fone
      (flatMatD radial d (flat.filter fun term => decide (term.1 ≠ 0))).trace
    let ab := photonSplit d P q t.kin.Q t.kin.i
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ ∧
          spin4 (Γ.g.field hL) (σ hL).1 = 0 ∧ spin4 (Γ.g.field hR) (σ hR).1 = 0),
        colorFactorD t σ *
          ((gluonDensity d (adjOf (Γ.g.field hL) (σ hL).2)
            (adjOf (Γ.g.field hR) (σ hR).2)).map fun (c, left, right) =>
              c * (-ab.1 * projected .metric left right + ab.2 * projected .momenta left right)).sum

/-- **[G.37.E21]** An uncut line away from the target carries the momentum of
an external leg if its routing agrees up to orientation. As in [GE.E27b],
these lines identify insertions that must be amputated before evaluating the
on-shell propagators. -/
def externalInsertion (R : MomentumRouting Γ) : Bool :=
  let atTarget := fun h => Γ.g.kind (Γ.g.vtx h) == .target
  let same := fun h k =>
    R.qCoeff h == R.qCoeff k &&
      (List.finRange Γ.g.loops).all fun j => R.loopCoeff h j == R.loopCoeff k j
  (List.finRange Γ.g.nH).any fun h =>
    !atTarget h && !atTarget (Γ.g.pair h) && !Canon.isCut (Γ := Γ) h &&
      Γ.g.field h != .eikonal &&
      (List.finRange Γ.g.nH).any fun k =>
        atTarget k && (Γ.g.field h == Γ.g.field k || Γ.g.field h == (Γ.g.field k).dual) &&
          (same h k || same h (Γ.g.pair k))

/-- **[G.37.E22]** Order-two residue contribution of a labelled Born endpoint.
B42 counts one factor [G.37.E13] for each of the two external legs. -/
noncomputable def treeResidue (ct : CounterTerms nf) (a : Parton nf) (ε : ℂ)
    (born : CoeffFn) : CoeffFn :=
  ⟨2 * externalFieldFactor ct a ε * born.delta, 0, 0⟩

/-- **[G.38.E1]** Linear field-strength contribution to the gluon PDF
operator in Q7. Each endpoint contributes `k⁺ ε_T − ε⁺ k_T`. The two
momenta are oriented towards their operator insertions on the respective
sides, with the derivative phase on the right conjugated. The transverse
inner product contracts the two field strengths. This is the integer
transverse-dimension tensor before CDR. -/
noncomputable def gluonOperatorLinear {n : ℕ} (zP kLplus kRplus eLplus eRplus : ℝ)
    (kL kR eL eR : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (kLplus • eL - eLplus • kL) (kRplus • eR - eRplus • kR) / zP

/-- **[G.38.E2]** For a unit transverse polarization and collinear Born
kinematics the linear gluon operator gives `P⁺`, cancelling the measurement
Jacobian of [G.37.E9]. -/
theorem gluonOperatorLinear_born {n : ℕ} (Pplus : ℝ) (e : EuclideanSpace ℝ (Fin n))
    (hP : Pplus ≠ 0) (he : inner ℝ e e = 1) :
    gluonOperatorLinear Pplus Pplus Pplus 0 0 0 0 e e = Pplus := by
  simp only [gluonOperatorLinear, zero_smul, sub_zero, real_inner_smul_left,
    real_inner_smul_right, he, mul_one]
  exact mul_div_cancel_right₀ Pplus hP

end DISFact.PartonicEval
