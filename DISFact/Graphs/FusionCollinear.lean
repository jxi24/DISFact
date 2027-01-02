import DISFact.Graphs.FusionProjection

/-!
# [GE.E24u′] Quark projection on a fusion ladder

Cut the cycle at the two quark attachments of the collinear region.
Both boundary propagators stay in the collinear trace. The hard trace
contains the two currents and the cut line between them. A second, outer
gluon projection acts on the two target slots of the collinear trace.
This file does not change the active approximator or evaluator.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E24u′]** Rotate the outgoing fermion cycle to the attachment
leaving the collinear region. [GE.E10c.h1] reverses the two attachment
roles for the antiquark case. In flow order the four vertices must be
a quark-gluon vertex, both currents, then the other quark-gluon vertex. -/
def fusionLadderOrder (Γ : CutGraph nf) (hs : List (Fin Γ.g.nH))
    (l r : Fin Γ.g.nH) : Option (List (Fin Γ.g.nH)) := do
  let .quark hO hI := pairFlow (Γ := Γ) (.quark l r) | none
  let pos := hs.idxOf hO
  let [a, b, c, e] := hs.drop pos ++ hs.take pos | none
  let side := fun h => Γ.side (Γ.g.vtx h)
  let qqg := fun h => match Γ.g.kind (Γ.g.vtx h) with | .qqg _ => true | _ => false
  let photon := fun h => (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome
  guard (a == hO && c == Γ.g.pair hI && side l && !side r &&
    side a == side b && side c == side e && side b != side c &&
    qqg a && photon b && photon c && qqg e)
  return [a, b, c, e]

/-- **[GE.E24u′]** The single quark marker and the ordered nested
gluon-quark markers are the two supported shapes. For the latter, use
the target-end order check from the single D2 branch. -/
noncomputable def fusionCollinearChain (t : Term Γ) :
    Option (Fin Γ.g.nV × List (Fin Γ.g.nH) × Option (Fin Γ.g.nH × Fin Γ.g.nH)) := do
  match t.pairProj with
  | [.quark l r] =>
    let (v, hs) ← fusionChain { t with pairProj := [] }
    let order ← fusionLadderOrder Γ hs l r
    return (v, order, none)
  | [.gluon gl gr, .quark l r] =>
    let (v, hs, x, y) ← fusionProjectedChain { t with pairProj := [.gluon gl gr] }
    let order ← fusionLadderOrder Γ hs l r
    return (v, order, some (x, y))
  | _ => none

/-- **[GE.E24u′]** Split [GE.E24z2] on a cycle in the order returned by
`fusionLadderOrder`. The hard word is V(c) L(b) V(b). The collinear word
L(a) V(a) L(e) V(e) L(c) includes each target entry with coefficient one.
Only the hard trace contains photon labels. -/
noncomputable def fusionLadderTrace (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (a b c e : Fin Γ.g.nH) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) : ℂ :=
  let hard := fun pm =>
    let word := [vertexLineD t pm ch (Γ.g.vtx c), quarkLineD t H η b,
      vertexLineD t pm ch (Γ.g.vtx b)].foldr fmul fone
    (flatMatD H d (fmul gMinusLine word)).trace
  let coll := chainLineD t H η .metric [c, e, a] ch
  let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
  ((-ab.1) * hard .metric + ab.2 * hard .momenta) *
    (flatMatD H d (fmul gPlusLine coll)).trace

/-- **[GE.E26h]** Staged ladder numerator for the collinear and nested
terms. The factor term supplies both words. The original target end
supplies the physical transverse momentum in the D2 weights. -/
noncomputable def preIntegrandFusCollinear (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    Option ℂ := do
  let (v, [a, b, c, e], outer) ← fusionCollinearChain t | none
  let tr := fusionLadderTrace t.factorTerm H η d a b c e
  let pref := 1 / (4 * Real.pi : ℂ)
  match outer with
  | none => return pref * fusionSum t H v fun σ => tr (fusionSlots σ)
  | some (l, r) =>
    let k := t.vertexMom l H.loops
    guard (0 < k.plus)
    let hard := fun i j : Fin 2 =>
      tr ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry fun h =>
        if h = l then i.succ.castSucc else j.succ.castSucc))
    return pref * fusionSum t H v fun σ =>
      fusionHardPair k hard (spin4 (Γ.g.field l) (σ l).1) (spin4 (Γ.g.field r) (σ r).1)

/-- **[GE.E26h]** The ladder branch never overlaps the exact DIS or
single D2 numerator, independently of the graph labelling. -/
theorem fusionCollinear_disjoint (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandFusCollinear t H η d = none ∨
    (preIntegrandFus t H η d = none ∧ preIntegrandFusD2 t H η d = none) := by
  cases hp : t.pairProj with
  | nil => left; simp [preIntegrandFusCollinear, fusionCollinearChain, hp]
  | cons p ps =>
    have h : preIntegrandFus t H η d = none := by
      simp [preIntegrandFus, fusionChain, hp, guard]
    cases p with
    | quark l r => exact Or.inr ⟨h, by simp [preIntegrandFusD2, fusionProjectedChain, hp]⟩
    | gluon l r =>
      cases ps with
      | nil => left; simp [preIntegrandFusCollinear, fusionCollinearChain, hp]
      | cons q qs => exact Or.inr ⟨h, by simp [preIntegrandFusD2, fusionProjectedChain, hp]⟩

end DISFact.GE
