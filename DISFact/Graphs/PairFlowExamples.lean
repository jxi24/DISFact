import DISFact.Graphs.PairFlow
import DISFact.Graphs.PairChainNestExamples

/-!
# Check: an antiquark-target projection off the target lines (Q-B61-antiq (a))

The `ctQuark` handbag [R.15a.3.c3] with every quark field reversed (`ctQuarkLeftBar`): the target's
left leg `0` is an antiquark half-edge (the quark enters the target on the left, as for an
antiquark target, Q-G8), the quark flow is target `1` → photon (right) → cut → photon (left) →
`ctQuark` → target `0`. The region `A = {target, ctQuark}` has the projection `.quark 6 1` (`A`
ends, Q-B61-ends (a)), whose left `A` end `6` is an antiquark half-edge: the quark enters `A` at
`6` and leaves at `1`. Before Q-B61-antiq (a), [GE.E24y1] gave it no chain position, so the term
had no chain and the `d`-dimensional value `0`. Now its fermion-flow orientation `.quark 1 6` has
the positions `(0, 2)` on the chain `[1, 5, 3, 7]`, and [GE.E26c] evaluates it by [GE.E26e].
-/

namespace DISFact

namespace GE

variable {nf : ℕ}

/-- **[GE.15.pf8.h1] The `ctQuark` handbag with the quark flow reversed** (the antiquark-target
version of [R.15a.3.c3]): as `CtGraphs.ctQuarkLeft f` with every quark half-edge an antiquark one
and vice versa. -/
abbrev ctQuarkLeftBar (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 8
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3]
      kind := ![.target, .current f, .current f, .ctQuark f 1]
      pair := ![7, 4, 5, 6, 1, 2, 3, 0]
      pair_invol := by decide
      field := ![.antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .quark f] }
  side := ![true, true, false, true]

/-- **[GE.15.pf8.h2]** The quark attachments [RG.11.d9] of `A = {0, 3}` in `ctQuarkLeftBar`:
`6` (left, the `ctQuark` end of the line photon → `ctQuark`) and `1` (the right target leg). -/
theorem ctQuarkLeftBar_quarkAttach (f : Fin nf) :
    quarkAttach (ctQuarkLeftBar f) {0, 3} true = {6} ∧
      quarkAttach (ctQuarkLeftBar f) {0, 3} false = {1} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    simp [CutGraph.isQuarkLike]

/-- **[GE.15.pf8.h3]** The region term of `A = {0, 3}` in `ctQuarkLeftBar` is the single term
with the quark pair projection `.quark 6 1`, whose left `A` end `6` is an antiquark half-edge. -/
theorem ctQuarkLeftBar_approxTerm (f : Fin nf) (t : Term (ctQuarkLeftBar f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2⟩ := ctQuarkLeftBar_quarkAttach f
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[GE.15.pf8] Antiquark-target projection off the target lines** (Q-B61-antiq (a)): for a DIS
base term of `ctQuarkLeftBar`, every term of `approxTerm {0, 3}` has the projection `.quark 6 1`
with `6` an antiquark half-edge, the chain [GE.E24u] `[1, 5, 3, 7]`, is not a target-line
projection [GE.E24y], has the cut positions `[(0, 2)]` [GE.E24y3] (those of `.quark 1 6`), and its
`d`-dimensional pre-integrand [GE.E26c] is [GE.E26e] (old: no chain position, value `0`). -/
theorem pairChain_ctQuarkLeftBar_approxTerm (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeftBar f)) :
    ∀ u ∈ (approxTerm {0, 3} (Term.base k R)).support,
      u.pairProj = [.quark 6 1] ∧ (ctQuarkLeftBar f).g.field 6 = .antiquark f ∧
        pairChain u = some [1, 5, 3, 7] ∧ pairOnTargets [1, 5, 3, 7] u.pairProj = false ∧
        pairCuts [1, 5, 3, 7] u.pairProj = some [(0, 2)] ∧
        ∀ (H : HardSplit (ctQuarkLeftBar f)) (η : ℝ) (d : ℂ),
          preIntegrandPPD u H η d = preIntegrandPPN u.factorTerm H η d [1, 5, 3, 7] 0 := by
  intro u hu
  rw [ctQuarkLeftBar_approxTerm, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have hc0 : openChain (Term.base k R) = some [1, 5, 3, 7] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk]
  have hc : openChain { (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))) with pairProj := [] } =
        some [1, 5, 3, 7] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))).pairProj = [.quark 6 1] := rfl
  have hcut : pairCuts (Γ := ctQuarkLeftBar f) [1, 5, 3, 7] [.quark 6 1] =
      some [(0, 2)] := by
    rw [pairCuts_singleton]
    rfl
  have hch := pairChain_of_pairCuts _ _ [(0, 2)] hc (hp ▸ hcut)
  have hon : pairOnTargets (Γ := ctQuarkLeftBar f) [1, 5, 3, 7] [.quark 6 1] = false := rfl
  refine ⟨hp, rfl, hch, hp ▸ hon, hp ▸ hcut, fun H η d => ?_⟩
  exact preIntegrandPPD_of_not_pairOnTargets _ _ 0 hch rfl (hp ▸ hon) H η d

end GE

end DISFact
