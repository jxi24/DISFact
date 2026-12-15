import DISFact.Graphs.PairChainD

/-!
# Pair projections on any chain line (B61 option (a), extension)

The project lead approved on 2026-12-09 (B61 option (a)) to extend the `d`-dimensional
pair-projection evaluator from projections on the two target lines to projections on any line of
the open quark chain: region terms `C_R Γ` whose collinear subgraph is larger than the target (e.g.
`A = {target, ctQuark}` of the `ctQuark` handbag) and nested terms with strictly nested
projections. The definitions [GE.E24y]–[GE.E24y3], [GE.E24z]–[GE.E24z4], [GE.E26d], [GE.E26e] are in
`GraphExpr.lean`. This file has their lemmas:
* [GE.15.pe1], [GE.15.pe2]: [GE.E26c] is [GE.E26d] on target-line projections, [GE.E26e] otherwise;
* [GE.15.pe3]: a single projection has cut positions iff it has a chain position;
* [GE.15.pe4]: gluon pair projections stay outside the scope (value `0`);
* [GE.15.pe5]: nested cut positions put a term in the scope of [GE.E24u].
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.pe1]** In the scope of [GE.E24u], a projection on the target lines [GE.E24y] is
evaluated by the target-line form [GE.E26d] (the first version of [GE.E26c]). -/
theorem preIntegrandPPD_of_pairOnTargets (t : Term Γ) (hs : List (Fin Γ.g.nH))
    (vT : Fin Γ.g.nV) (hc : pairChain t = some hs)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (ho : pairOnTargets hs t.pairProj = true) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandPPD t H η d = preIntegrandPPT t.factorTerm H η d hs vT := by
  simp [preIntegrandPPD, hc, hT, ho]

/-- **[GE.15.pe2]** In the scope of [GE.E24u], projections not on the target lines are evaluated
by the nested form [GE.E26e]. -/
theorem preIntegrandPPD_of_not_pairOnTargets (t : Term Γ) (hs : List (Fin Γ.g.nH))
    (vT : Fin Γ.g.nV) (hc : pairChain t = some hs)
    (hT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (ho : pairOnTargets hs t.pairProj = false) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandPPD t H η d = preIntegrandPPN t.factorTerm H η d hs vT := by
  simp [preIntegrandPPD, hc, hT, ho]

/-- **[GE.15.pe3]** The cut positions [GE.E24y3] of a single projection are its chain position
[GE.E24y1]. -/
theorem pairCuts_singleton (hs : List (Fin Γ.g.nH)) (p : PairProj Γ) :
    pairCuts hs [p] = (pairPos hs p).map fun x => [x] := by
  cases h : pairPos hs p <;> simp [pairCuts, h, pairNested]

/-- **[GE.15.pe4]** A term whose only pair projection is a gluon projection is outside the scope
of [GE.E24u] (not covered by the extension; `d`-dimensional value `0`). -/
theorem pairChain_eq_none_of_gluon (t : Term Γ) (gl gr : Fin Γ.g.nH)
    (h : t.pairProj = [.gluon gl gr]) : pairChain t = none := by
  unfold pairChain
  rw [h]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [pairOnTargets, pairCuts_singleton, pairPos]
  · rfl

/-- **[GE.15.pe5]** A term with nested cut positions [GE.E24y3] on the chain of the unprojected
term is in the scope of [GE.E24u]. -/
theorem pairChain_of_pairCuts (t : Term Γ) (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ))
    (ho : openChain { t with pairProj := [] } = some hs) (hc : pairCuts hs t.pairProj = some cs) :
    pairChain t = some hs := by
  have hne : t.pairProj.isEmpty = false := by
    cases hp : t.pairProj with
    | nil => simp [hp, pairCuts] at hc
    | cons _ _ => rfl
  simp [pairChain, hne, ho, hc]

end GE

end DISFact
