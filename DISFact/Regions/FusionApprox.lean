import DISFact.Regions.Approximator
import DISFact.Graphs.FusionCollinear

/-!
# [RG.11.d8] Staged nested approximation of the fusion ladder

D2 retains the quark projection of the larger collinear region when
the target-only region projects the two external gluons. This module
does not change the active approximation or the region recursion.
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[RG.11.d8]** One choice of physical gluons. Keep their hard
ends out of the K-gluon set. Record their target ends in the projection. -/
noncomputable def fusionGluonTerm (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (l r : Fin Γ.g.nH) : GE.Term Γ :=
  addPair (.gluon l r) (kGluonsExcept A {Γ.g.pair l, Γ.g.pair r} (onShellHard (momProj A t)))

/-- **[RG.11.d8]** Staged one-loop D2 extension. Only the nested step
with a single existing quark pair and no quark attachments needs a
different term. In particular an existing gluon pair is never doubled. -/
noncomputable def fusionApproxTerm (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ) :
    GE.GraphExpr Γ :=
  match t.pairProj with
  | [.quark _ _] =>
    if quarkAttach Γ A true = ∅ ∧ quarkAttach Γ A false = ∅ then
      ∑ l ∈ physGluonAttach Γ A true, ∑ r ∈ physGluonAttach Γ A false,
        Finsupp.single (fusionGluonTerm A t l r) 1
    else approxTerm A t
  | _ => approxTerm A t

/-- **[RG.11.d8]** No change on first application. -/
theorem fusionApproxTerm_first (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (h : t.pairProj = []) : fusionApproxTerm A t = approxTerm A t := by
  simp [fusionApproxTerm, h]

/-- **[RG.11.d8]** The ladder with a unique physical leg per side
contributes exactly one term with coefficient one. -/
theorem fusionApproxTerm_ladder (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {l r a b : Fin Γ.g.nH} (hp : t.pairProj = [.quark a b])
    (ql : quarkAttach Γ A true = ∅) (qr : quarkAttach Γ A false = ∅)
    (gl : physGluonAttach Γ A true = {l}) (gr : physGluonAttach Γ A false = {r}) :
    fusionApproxTerm A t = Finsupp.single (fusionGluonTerm A t l r) 1 := by
  simp [fusionApproxTerm, hp, ql, qr, gl, gr]

/-- **[RG.11.d8]** The outer gluon pair precedes the inner quark pair. -/
theorem fusionGluonTerm_nested (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {l r a b : Fin Γ.g.nH} (hp : t.pairProj = [.quark a b])
    (hd : sharesEnd (Γ := Γ) (.gluon l r) (.quark a b) = false) :
    (fusionGluonTerm A t l r).pairProj = [.gluon l r, .quark a b] := by
  change (if t.pairProj.any (sharesEnd (.gluon l r)) then t.pairProj
    else .gluon l r :: t.pairProj) = _
  simp [hp, hd]

/-- **[RG.11.d8]** The physical momentum at any vertex of A is unchanged,
including its transverse components used by the D2 weight. -/
theorem fusionGluonTerm_targetMom (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (l r h : Fin Γ.g.nH) (L : GE.FullLoop Γ) (ha : Γ.g.vtx h ∈ A) :
    (fusionGluonTerm A t l r).vertexMom h L = t.vertexMom h L := by
  simp [fusionGluonTerm, addPair, kGluonsExcept, onShellHard, momProj, GE.Term.vertexMom, ha]

/-- **[RG.11.d8]** The two selected hard ends keep their previous
numerators. Neither becomes a K-gluon in this step. -/
theorem fusionGluonTerm_physical (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    (l r : Fin Γ.g.nH) :
    (fusionGluonTerm A t l r).gnum (Γ.g.pair l) = t.gnum (Γ.g.pair l) ∧
    (fusionGluonTerm A t l r).gnum (Γ.g.pair r) = t.gnum (Γ.g.pair r) := by
  simp [fusionGluonTerm, addPair, kGluonsExcept, onShellHard, momProj]

/-- **[RG.11.d8]** The staged nested term feeds the same directed
fermion cycle to the trace as the inner projection. Only the outer
target slots are added. -/
theorem fusionGluonTerm_chain (A : Finset (Fin Γ.g.nV)) (t : GE.Term Γ)
    {l r a b : Fin Γ.g.nH} {v : Fin Γ.g.nV} {hs order : List (Fin Γ.g.nH)}
    (hp : t.pairProj = [.quark a b])
    (hd : sharesEnd (Γ := Γ) (.gluon l r) (.quark a b) = false)
    (hc : GE.fusionChain { t with pairProj := [] } = some (v, hs))
    (ho : GE.fusionLadderOrder Γ hs a b = some order)
    (he : GE.targetFactorEdges t v = [l, r]) :
    GE.fusionCollinearChain (fusionGluonTerm A t l r) = some (v, order, some (l, r)) := by
  have hc' : GE.fusionChain { fusionGluonTerm A t l r with pairProj := [] } =
      some (v, hs) := hc
  have he' : ∀ ps, GE.targetFactorEdges { fusionGluonTerm A t l r with pairProj := ps } v =
      [l, r] := fun _ => he
  simp [GE.fusionCollinearChain, fusionGluonTerm_nested A t hp hd,
    GE.fusionProjectedChain, hc', he', ho, guard]

end DISFact
