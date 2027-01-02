import DISFact.Graphs.PartonicEval

/-!
# [GE.E26h] Fusion on an unamputated gluon pair

Staged exact DIS and quark PDF ladders at order two. A missing value means
the graph or term is outside this implementation. In particular no projected
term is assigned an exact trace. Neither function is called by [GE.15].
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E24f1]** Target vertex for a single external gluon on each side.
The shared external-leg test checks fields and sides, without inserting a
partonic density or imposing partonic momenta. -/
def fusionTarget (Γ : CutGraph nf) : Option (Fin Γ.g.nV) :=
  letI : Decidable (partonicTreeLegs Γ .gluon) := by unfold partonicTreeLegs; infer_instance
  if partonicTreeLegs Γ .gluon ∧ Γ.g.gPower = 2 ∧ innerGluonReps (Γ := Γ) = [] then
    (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target
  else none

/-- **[GE.E24f1]** A target with other leg content cannot enter either branch. -/
theorem fusionTarget_none (h : ¬ partonicTreeLegs Γ .gluon) : fusionTarget Γ = none := by
  simp [fusionTarget, h]

/-- **[GE.E24f1]** The exact DIS cycle, counted once by [G.37.E18]. -/
def fusionChain (t : Term Γ) : Option (Fin Γ.g.nV × List (Fin Γ.g.nH)) := do
  guard (t.kin.pdf.isNone && t.pairProj.isEmpty)
  let v ← fusionTarget Γ
  let hs ← PartonicEval.fusionCycle Γ
  return (v, hs)

/-- **[GE.E24f1]** Every accepted cycle is the one chosen by the partonic oracle. -/
theorem fusionChain_cycle {t : Term Γ} {v : Fin Γ.g.nV} {hs : List (Fin Γ.g.nH)}
    (h : fusionChain t = some (v, hs)) : PartonicEval.fusionCycle Γ = some hs := by
  cases hc : PartonicEval.fusionCycle Γ <;>
    simp [fusionChain, hc, guard, Option.bind_eq_some_iff] at h; grind

/-- **[GE.E26h]** One unamputated basis slot at each target gluon, with
the spin label read at the target end regardless of the representative. -/
noncomputable def fusionSlots (σ : Assign Γ) : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :=
  (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)

/-- **[GE.E26h]** The closed word includes the vertex at the starting edge.
The incoming slots are already supplied by the target, so there is no
external propagator or polarization average. -/
noncomputable def fusionTraceWith (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (pm : PhotonMode) : ℂ :=
  let word := (hs.reverse.flatMap fun h =>
    [quarkLineD t H η h, vertexLineD t pm ch (Γ.g.vtx h)]).foldr fmul fone
  (flatMatD H d word).trace

/-- **[GE.E26h]** Exact trace with both target basis slots unchanged. -/
noncomputable def fusionTrace (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (σ : Assign Γ) (pm : PhotonMode) : ℂ :=
  fusionTraceWith t H η d hs (fusionSlots σ) pm

/-- **[GE.E26h]** Common label, cut sign and target sum. Keep the target
on the original term and evaluate hard factors on the factor term. -/
noncomputable def fusionSum (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (F : Assign Γ → ℂ) : ℂ :=
  let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
  label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      colorFactorD t.factorTerm σ * targetFactor t σ H.loops v * F σ

/-- **[GE.E26h]** Staged DIS numerator with the two photon contractions. -/
noncomputable def preIntegrandFus (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    Option ℂ := do
  let (v, hs) ← fusionChain t
  let u := t.factorTerm
  let ab := photonSplit d u.kin.projectorP u.kin.q u.kin.Q u.kin.i
  return (1 / (4 * Real.pi : ℂ)) * fusionSum t H v fun σ =>
    let tr := fusionTrace u H η d hs σ
    (-ab.1) * tr .metric + ab.2 * tr .momenta

/-- **[GE.E32f1]** Match a single operator path and account for both
gluon vertices. Each Wilson attachment removes one fermion propagator.
The flag distinguishes the ladder from the other three attachments. -/
def pdfPairPath (wilson : Bool) (Γ : CutGraph nf) (b : Parton nf) : Option (List (Fin Γ.g.nH)) := do
  let h ← (List.finRange Γ.g.nH).find? fun e =>
    Γ.g.kind (Γ.g.vtx e) == .pdfOp b &&
      (match Γ.g.field e with | .quark _ => true | _ => false)
  let path := h :: walkQuark Γ.g.nH h
  let last := Γ.g.vtx (Γ.g.pair (path.getLast (by simp [path])))
  let vs := List.finRange Γ.g.nV
  let ws := vs.filter fun v => Γ.g.kind v == .eikonalG
  guard ((!ws.isEmpty) == wilson && path.length + ws.length == 3 && last != Γ.g.vtx h &&
    Γ.g.kind last == .pdfOp b &&
    path.tail.all (fun e => match Γ.g.kind (Γ.g.vtx e) with | .qqg _ => true | _ => false) &&
    vs.all (fun v => Γ.g.kind v == .target || Γ.g.kind v == .eikonalG || v == last ||
      path.any (fun e => Γ.g.vtx e == v)))
  return path

/-- **[GE.E32f1]** Join the two fermion operators through exactly two
quark-gluon vertices with the spectator between them. -/
def pdfFusionPath (Γ : CutGraph nf) (b : Parton nf) : Option (List (Fin Γ.g.nH)) :=
  pdfPairPath false Γ b

/-- **[GE.E32f1]** The quark or antiquark operator closes the open word.
The gluon operator instead uses the adjoint branch [G.38]. -/
noncomputable def pdfFusionSign : Parton nf → Option ℂ
  | .quark _ => some 1
  | .antiquark _ => some antiquarkOpSign
  | .gluon => none

/-- **[GE.E32f1]** Staged PDF ladder. The target supplies the two gluon
slots in place of the external-state density of [G.38.E6]. -/
noncomputable def pdfFusPre (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    Option ℂ := do
  let (b, _) ← t.kin.pdf
  let s ← pdfFusionSign b
  guard t.pairProj.isEmpty
  let v ← fusionTarget Γ
  let path ← pdfFusionPath Γ b
  let u := t.factorTerm
  return eikLinesD u H η * fusionSum t H v fun σ =>
    let word := chainLineD u H η .metric path (fusionSlots σ)
    (flatMatD H d (fmul word (pdfJunction s))).trace

/-- **[GE.E32f1]** No gluon operator is counted in the quark PDF branch. -/
theorem pdfFusPre_gluon {t : Term Γ} (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {ξ : ℝ} (h : t.kin.pdf = some (.gluon, ξ)) : pdfFusPre t H η d = none := by
  simp [pdfFusPre, h, pdfFusionSign]

/-- **[GE.E26h]** The DIS and PDF branches have disjoint support. -/
theorem fusion_disjoint (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandFus t H η d = none ∨ pdfFusPre t H η d = none := by
  cases hp : t.kin.pdf with
  | none => right; simp [pdfFusPre, hp]
  | some p => left; simp [preIntegrandFus, fusionChain, hp, guard]

end DISFact.GE
