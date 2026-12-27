import DISFact.Graphs.GraphExpr
import DISFact.Graphs.SelfEnergy
import DISFact.DimReg.Sphere
import DISFact.DimReg.SplitIsotropic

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
of the radius, including the quartic terms in the four quark propagators.
Use the shared [GE.E12b] loop factor (B49 review decision 2026-12-08).
The fusion cycle crosses the cut twice, so the factor is `1` and the
two positive-energy slashes give the sewn spin-sum trace. -/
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

/-! ### Routed DIS terms with the external momentum fixed -/

open Filter Topology MeasureTheory

/-- **[G.37.E36]** A zero-amplitude carrier for the shared GE term.
The partonic density is contracted directly, outside the target interface. -/
private def carrierTarget (nf : ℕ) (p : ℝ) (hp : 0 < p) : TargetSubgraph nf where
  Pplus := p
  Pplus_pos := hp
  m := 1
  m_pos := one_pos
  amp := fun _ _ _ _ => 0
  amp_exchange := by simp [TargetLegAmplitude.ExchangeLaw]

/-- **[G.37.E23]** A carrier for the shared GE rules. Its plus momentum is chosen
so that the routed photon has the massless DIS components at fraction `z`.
The evaluator supplies the external momentum and density independently. -/
noncomputable def disTerm (th : QCDTheory) (ct : CounterTerms th.nf)
    {Γ : CutGraph th.nf} (R : MomentumRouting Γ) (i : StructFn) (Q μ z : ℝ)
    (hQ : 0 < Q) (hz : 0 < z) : Term Γ :=
  let xn := xNachtmann 1 1 Q
  have hxn : 0 < xn := by unfold xn xNachtmann; positivity
  let carrier := carrierTarget th.nf (z / xn) (div_pos hz hxn)
  Term.base (disKin th ct carrier i 1 Q μ) R

/-- **[G.37.E24]** The carrier gives the massless photon momentum, in the frame
with external parton plus momentum one. -/
theorem disTerm_q (th : QCDTheory) (ct : CounterTerms th.nf)
    {Γ : CutGraph th.nf} (R : MomentumRouting Γ) (i : StructFn) (Q μ z : ℝ)
    (hQ : 0 < Q) (hz : 0 < z) :
    (disTerm th ct R i Q μ z hQ hz).kin.q = photonMom 1 0 z Q := by
  have hx : xNachtmann 0 z Q = z := by norm_num [xNachtmann]
  have hn : xNachtmann 1 1 Q ≠ 0 := by unfold xNachtmann; positivity
  simp only [disTerm, Term.base, disKin, Kin.q, Bool.false_eq_true, ↓reduceIte, photonMom, carrierTarget, hx, mul_one]
  simp only [mul_assoc, mul_div_cancel₀ _ hn]

/-- **[G.37.E25]** External momentum constraint for a graph with a matched pair
of target legs. The left leg is outgoing from the target. A unit coefficient
eliminates that coordinate with unit Jacobian. -/
noncomputable def externalPoint (R : MomentumRouting Γ) (q : LC) :
    Option (Fin Γ.g.nH × Fin Γ.g.nH × FullLoop Γ) := do
  let hs := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
  let hL ← hs.find? (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h)))
  let hR ← hs.find? (fun h => !Γ.side (Γ.g.vtx (Γ.g.pair h)))
  let k ← (List.finRange Γ.g.loops).find? fun k =>
    R.loopCoeff hL k == 1 || R.loopCoeff hL k == -1
  return (hL, hR, pinExternal R q (momentum 1) hL k (fun _ => ⟨0, 0, 0⟩))

/-- **[G.37.E26]** Move from the pinned point along the single hard direction.
All other transverse momenta are collinear, so a scalar contraction can be
evaluated at a physical representative of transverse radius `ρ`. -/
noncomputable def hardPoint (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (lp lm ρ : ℝ) :
    HardSplit Γ :=
  let l : LC := ⟨lp, lm, EuclideanSpace.single 0 ρ⟩
  ⟨0, fun j => lcAdd (L j) (lcZsmul (c j) l), 0, false⟩

/-- **[G.37.E27]** Contract a GE open-chain matrix with the colour and spin
average of the external fermion in matrix order. -/
noncomputable def quarkContraction (t : Term Γ) (h0 hT : Fin Γ.g.nH)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
    let s := spin4 (Γ.g.field h0) (σ h0).1
    let r := spin4 (Γ.g.field hT) (σ hT).1
    colorFactorD t σ *
      quarkDensity 1 s r (col3 (Γ.g.field h0) (σ h0).2)
        (col3 (Γ.g.field hT) (σ hT).2) * M r s

/-- **[G.37.E28]** Open-chain DIS numerator with the massless photon projector,
external fermion density and labelled graph weight. The longitudinal
projector's vector is obtained by replacing the photon label in the shared
flat line. -/
noncomputable def quarkDISNumerator (t : Term Γ) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) : ℂ :=
  match openChain t with
  | some (h0 :: hs) =>
    let hk := (h0 :: hs).getLast (by simp)
    let choices := ((gluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections
    let terms := choices.flatMap (chainLineD t H η .metric (h0 :: hs))
    let pTerms := terms.map fun (w, atoms) =>
      (w, atoms.map fun
        | .idx j => if j = Γ.g.nH then .vec (cvec (momentum 1)) else .idx j
        | a => a)
    let ab := photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i
    let M := (-ab.1) • flatMatD H d terms + ab.2 • flatMatD H d pTerms
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      quarkContraction t h0 (Γ.g.pair hk) M
  | _ => 0

/-- **[G.37.E29]** Light-front normalization of one hard loop. The numerator
rules already include the vertex factors of `4π`. -/
noncomputable def hardMeasure (ε : ℂ) : ℂ := ((2 * Real.pi : ℂ) ^ (4 - 2 * ε))⁻¹

/-- **[G.37.E30]** Two-particle contribution after imposing the target constraint.
Route the cut representative to plus momentum `y (p+q)⁺` and use its
positive-energy mass shell. The residual sphere enforces the second cut. -/
noncomputable def disTwoBody (t : Term Γ) (a : Parton nf) (hL hR h : Fin Γ.g.nH)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (z : ℝ) (ε : ℂ) : ℂ :=
  let q := t.kin.q
  let K := lcAdd (momentum 1) q
  let p0 := t.propMom h L
  let slope : ℝ := ((∑ j, t.route.loopCoeff h j * c j : ℤ) : ℝ)
  ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
    hardMeasure ε * twoParticleCut t.kin.Q z (fun ε' y ρ =>
      let pp := y * K.plus
      let lp := (pp - p0.plus) / slope
      let lm := (ρ ^ 2 / (2 * pp) - p0.minus) / slope
      match a with
      | .gluon =>
        let H : HardSplit Γ := ⟨c, (hardPoint L c lp lm 0).loops, -ρ ^ 2, false⟩
        fusionPreIntegrand t H (momentum 1) q hL hR 0 (4 - 2 * ε')
      | _ => quarkDISNumerator t (hardPoint L c lp lm ρ) 0 (4 - 2 * ε')) ε

/-- **[G.37.E31]** Evaluate the virtual loop after pinning the external parton.
The minus integral at finite boundary regulator is followed by the transverse
integral in the collinear split and the endpoint continuation between
successive plus-momentum breakpoints. -/
noncomputable def virtualLoop (D : DimReg) (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (numerator : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ) : ℂ :=
  open Classical in
  let slope := fun h => (∑ j, t.route.loopCoeff h j * c j : ℤ)
  let lines := (List.finRange Γ.g.nH).filter fun h => slope h != 0
  let bps := (lines.map fun h =>
    -(t.propMom h L).plus / (slope h : ℝ)).dedup.insertionSort (· ≤ ·)
  hardMeasure ε *
    ((bps.zip bps.tail).map fun (lo, hi) =>
      DR.endpointDR (fun ε' x =>
        D.integral (FR.transverseDim ε') 0 fun _ ρ =>
          limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
            ∫ lm : ℝ, numerator (hardPoint L c (lo + x) lm ρ) η (4 - 2 * ε'))
        (hi - lo) ε).sum

/-- **[G.37.E32]** One-particle DIS contribution. At the endpoint the cut
enforces `z = 1` and leaves either a tree counterterm or a virtual hard loop. -/
noncomputable def disEndpoint (D : DimReg) (t : Term Γ) (L : FullLoop Γ) (ε : ℂ) : CoeffFn :=
  oneParticleCut t.kin.Q (ctCoeff t ε *
    FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
      match hardShape t.route with
      | .tree => quarkDISNumerator t ⟨0, L, 0, false⟩ 0 (4 - 2 * ε)
      | .one _ c => virtualLoop D t L c (quarkDISNumerator t) ε
      | .other => 0)

/-- **[G.37.E32r]** (B94-2, project lead 2026-12-22) The cut-line `ctQuark` graph with an external
parton: half the endpoint value [G.37.E32] of the residue term [GE.E27r], i.e.
`−½ ct(ctQuark f 1) ×` Born per graph. [G.37.E22] counts only the two external legs, so the cut
line is counted once. `0` for other insertions, external-leg insertions and `gaugeParam ≠ 1`. -/
noncomputable def disCutCt (D : DimReg) (R : MomentumRouting Γ) (t : Term Γ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if externalInsertion R || decide (t.kin.gaugeParam ≠ 1) then 0
  else match struckCt t, cutReps (Γ := Γ), externalPoint R t.kin.q with
    | some t', [_], some (_, _, L) =>
      let v := disEndpoint D t' L ε
      ⟨1 / 2 * v.delta, fun z => 1 / 2 * v.plus z, fun z => 1 / 2 * v.reg z⟩
    | _, _, _ => 0

/-- **[G.37.E33]** The order-two amputated DIS graph value for a quark,
antiquark or gluon target. The remaining cut constraint selects the endpoint or
two-particle branch. Old → new (B94-2, project lead 2026-12-22): on-shell insertions `0` →
[G.37.E32r], nonzero only for the cut-line `ctQuark` graphs.
Old → new (B120 item 1 (A), project lead 2026-12-23): two-particle profile `disTwoBody …` →
`disTwoBody … / i.weight z` ([G.3a]: `F₁`: 1, `F₂`: `z`), quark and gluon targets. The value is the
coefficient of `F₂/x` (Collins (8.83b): `F₂ = ∫ dξ F̂₂(x/ξ) f(ξ)`, so `C₂ = F̂₂(z)/z`), as [G.37.R11]
`realC2`. The one-particle terms sit at `z = 1`, where the weight is 1. The division is harmless at
`z → 0`: `conv` at `x` uses the regular part on `[x, 1]` only, and the physical `F̂₂` has a factor `z`. -/
noncomputable def disOneLoop (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if hQ : 0 < Q then
    if Γ.IsDIS ∧ partonicTreeLegs Γ a then
      match routing Γ with
      | none => 0
      | some R =>
        let atZ := fun z hz => disTerm th ct R i Q μ z hQ hz
        let endpoint := atZ 1 one_pos
        if externalInsertion R || onShellInsertion endpoint then disCutCt D R endpoint ε else
        match cutReps (Γ := Γ) with
        | [_] =>
          match externalPoint R endpoint.kin.q with
          | some (_, _, L) => disEndpoint D endpoint L ε
          | none => 0
        | h :: [_] =>
          match hardShape R with
          | .one _ c =>
            let profile := fun ε' z =>
              if hz : 0 < z ∧ z < 1 then
                let t := atZ z hz.1
                match externalPoint R t.kin.q with
                | some (hL, hR, L) => disTwoBody t a hL hR h L c z ε' / (i.weight z : ℂ)
                | none => 0
              else 0
            match a with
            | .gluon => ⟨0, 0, profile ε⟩
            | _ => ⟨DR.endpointDR profile 1 ε, profile ε, 0⟩
          | _ => 0
        | _ => 0
    else 0
  else 0

/-! ### PDF graphs with a shared open fermion chain -/

/-- **[G.38.E3]** The PDF measurement is the plus momentum of the cut Wilson
segment, oriented from left to right. -/
def pdfCutLine (Γ : CutGraph nf) : Option (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).find? fun h =>
    Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && Γ.g.field h == .eikonal

/-- **[G.38.E4]** Graph numerator for a quark or antiquark PDF with an open
fermion chain, using the GE operator and Wilson-line rules. -/
noncomputable def quarkPDFNumerator (t : Term Γ) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) : ℂ :=
  match pdfChain t with
  | some (h0 :: hs, ks, s) =>
    match ks.getLast? with
    | none => 0
    | some hk =>
      let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
      label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * eikLinesD t H η *
        quarkContraction t h0 (Γ.g.pair hk) (pdfMatD t H η d (h0 :: hs) ks s)
  | _ => 0

/-- **[G.38.E6]** Close the fermion chain through the PDF operator for a
gluon external state. The two quark-gluon vertices are contracted with the
CDR gluon density, and the spectator's cut fermion line lies on the cycle.
Use the shared [GE.E12b] loop factor (B49 review decision 2026-12-08).
The cut spectator carries the physical slash, sewn through the
tree-normalized PDF junction with loop factor `1`. -/
noncomputable def closedPDFNumerator (t : Term Γ) (b : Parton nf) (hL hR : Fin Γ.g.nH)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  open Classical in
  let start := (List.finRange Γ.g.nH).find? fun h =>
    Γ.g.kind (Γ.g.vtx h) == .pdfOp b &&
      (match Γ.g.field h with | .quark _ => true | _ => false)
  match start with
  | none => 0
  | some h0 =>
    let path := h0 :: walkQuark Γ.g.nH h0
    let hk := path.getLast (by simp [path])
    if Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) != .pdfOp b || path.length != 3 then 0 else
    let l := Γ.g.pair hL
    let r := Γ.g.pair hR
    let s := match b with | .antiquark _ => antiquarkOpSign | _ => 1
    let contracted := fun left right =>
      let ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :=
        [(l, (1, fusionEnd Γ left, fusionEnd Γ left)),
          (r, (1, fusionEnd Γ right, fusionEnd Γ right))]
      let flat := fmul (chainLineD t H η .metric path ch) (pdfJunction s)
      (flatMatD H d (flat.filter fun term => decide (term.1 ≠ 0))).trace
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * eikLinesD t H η *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ ∧
          spin4 (Γ.g.field hL) (σ hL).1 = 0 ∧ spin4 (Γ.g.field hR) (σ hR).1 = 0),
        colorFactorD t σ *
          ((gluonDensity d (adjOf (Γ.g.field hL) (σ hL).2)
            (adjOf (Γ.g.field hR) (σ hR).2)).map fun (w, left, right) =>
              w * contracted left right).sum

/-- **[G.38.E5]** Apply the PDF measurement in the hard loop's plus
component and one physical cut in its minus component. Both Jacobians
multiply the continued transverse integral. -/
noncomputable def pdfReal (D : DimReg) (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH)
    (numerator : HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ) : ℂ :=
  let slope := fun e : Fin Γ.g.nH =>
    ((∑ j, t.route.loopCoeff e j * c j : ℤ) : ℝ)
  let lp := (z - (t.propMom w L).plus) / slope w
  let p0 := t.propMom h L
  let pp := p0.plus + slope h * lp
  if 0 < pp ∧ slope w ≠ 0 ∧ slope h ≠ 0 then
    hardMeasure ε * FR.couplingSqFactor t.kin.μ ε *
      ((Real.pi / (pp * |slope w| * |slope h|) : ℝ) : ℂ) *
      D.integral (FR.transverseDim ε) 0 (fun _ ρ =>
        let lm := ((slope h * ρ) ^ 2 / (2 * pp) - p0.minus) / slope h
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          numerator (hardPoint L c lp lm ρ) η (4 - 2 * ε))
  else 0

/-- **[G.38.E7]** One-loop value of a fermion PDF. A Wilson bridge contributes
only at zero momentum fraction, outside the coefficient-function domain.
The loop integrals retain their `D` dependence. -/
noncomputable def fermionPDFOneLoop (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if Γ.IsPDF b ∧ partonicTreeLegs Γ a then
    match routing Γ, pdfCutLine Γ with
    | some R, some w =>
      let carrier := carrierTarget th.nf 1 one_pos
      let atZ := fun z => Term.base
        ⟨th.charge, th.gaugeParam, ct, carrier, .F2, 0, μ, μ, some (b, z), false⟩ R
      let t := atZ 1
      if externalInsertion R || onShellInsertion t then 0 else
      match externalPoint R t.kin.q, hardShape R with
      | some (hL, hR, L), .one _ c =>
        match cutReps (Γ := Γ) with
        | [] =>
          if a = b ∧ (t.propMom w L).plus = 1 then
            ⟨FR.couplingSqFactor μ ε * virtualLoop D t L c (quarkPDFNumerator t) ε, 0, 0⟩
          else 0
        | [h] =>
          let profile := fun ε' z =>
            if 0 < z ∧ z < 1 then
              let tz := atZ z
              let num := match a with
                | .gluon => closedPDFNumerator tz b hL hR
                | _ => quarkPDFNumerator tz
              pdfReal D tz L c w h num z ε'
            else 0
          match a with
          | .gluon => ⟨0, 0, profile ε⟩
          | _ => ⟨DR.endpointDR profile 1 ε, profile ε, 0⟩
        | _ => 0
      | _, _ => 0
    | _, _ => 0
  else 0

/-- **[G.38.E11]** A reduced PDF radial profile that is a single power
has zero continuation in `radialDimReg`. The graph reduction must establish
the radial profile on positive radii. -/
theorem radialPDF_scaleless (f : DRIntegrand 0) (c α s : ℂ)
    (hf : Set.EqOn (f 0) (fun ρ : ℝ => c * (ρ : ℂ) ^ α) (Set.Ioi 0)) :
    radialDimReg.integral s 0 f = 0 := by
  have hp : DR.radialDRAny (f 0) = 0 := by
    funext d
    rw [DR.radialDRAny_congr hf, DR.radialDRAny_const_mul ⟨DR.scalelessAdmissible α⟩,
      DR.radialDRAny_eq (DR.scalelessAdmissible α), DR.radialDR_scaleless]
    simp
  have ha : AnalyticAt ℂ (fun d => DR.sphereArea d * DR.radialDRAny (f 0) d) s := by
    simp [hp, analyticAt_const]
  simp [DR.radialDimReg_zero_apply _ ha, hp]

/-- **[G.38.E9]** The linear gluon operator in a fermion target with a
single cut spectator. The two operator legs carry the same momentum up to
orientation. Their field strengths annihilate the gauge-longitudinal
parts of the two propagators. Contract the remaining transverse tensor
against the two vertices of the open fermion chain. -/
noncomputable def linearGluonPDFNumerator (t : Term Γ) (z : ℝ)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  open Classical in
  let ops := (List.finRange Γ.g.nH).filter fun h =>
    Γ.g.kind (Γ.g.vtx h) == .pdfOp .gluon && Γ.g.field h == .gluon
  let start := (List.finRange Γ.g.nH).find? fun h =>
    Γ.g.kind (Γ.g.vtx h) == .target &&
      (match Γ.g.field h with | .quark _ => true | _ => false)
  match ops, start with
  | [e1, e2], some h0 =>
    let hs := h0 :: walkQuark Γ.g.nH h0
    let hk := hs.getLast (by simp [hs])
    if hs.length != 3 || Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) != .target then 0 else
    let l := Γ.g.pair e1
    let r := Γ.g.pair e2
    let p := t.propMom l H.loops
    let kT : LC := ⟨0, 0, p.perp⟩
    let n : GEnd := .lin [(1, [.vec (cvec wilsonDir)])]
    let nb : GEnd := .lin [(1, [.vec (cvec (momentum 1))])]
    let kt : GEnd := .lin [(1, [.vec (cvec kT)])]
    let pp2 : ℂ := (p.plus : ℂ) ^ 2
    let tensor : List (ℂ × GEnd × GEnd) :=
      [(-pp2, .label, .label), (pp2, n, nb), (pp2, nb, n),
        (p.plus, kt, n), (p.plus, n, kt), ((‖p.perp‖ ^ 2 : ℝ), n, n)]
    let flat := tensor.flatMap fun (w, left, right) =>
      fsmul w (chainLineD t H η .metric hs
        [(l, (1, fusionEnd Γ left, fusionEnd Γ left)),
          (r, (1, fusionEnd Γ right, fusionEnd Γ right))])
    let M := flatMatD H d (flat.filter fun term => decide (term.1 ≠ 0))
    let den := fun h => Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (sqD t H h) η
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    label * FR.CF / (2 * z * den l * den r) *
      (M * DiracModel4.slashM (cvec (momentum 1))).trace
  | _, _ => 0

/-- **[G.38.E10]** Real linear-gluon PDF on an external quark or antiquark. The Wilson
line is cut between the two field strengths and the fermion is the cut
spectator. -/
noncomputable def linearGluonPDF (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if Γ.IsPDF .gluon ∧ partonicTreeLegs Γ a then
    match routing Γ, pdfCutLine Γ, cutReps (Γ := Γ) with
    | some R, some w, [h] =>
      let carrier := carrierTarget th.nf 1 one_pos
      let atZ := fun z => Term.base
        ⟨th.charge, th.gaugeParam, ct, carrier, .F2, 0, μ, μ, some (.gluon, z), false⟩ R
      let t := atZ 1
      if externalInsertion R || onShellInsertion t then 0 else
      match externalPoint R t.kin.q, hardShape R with
      | some (_, _, L), .one _ c => ⟨0, 0, fun z =>
          if 0 < z ∧ z < 1 then
            let tz := atZ z
            pdfReal D tz L c w h (linearGluonPDFNumerator tz z) z ε
          else 0⟩
      | _, _ => 0
    | _, _, _ => 0
  else 0

end DISFact.PartonicEval
