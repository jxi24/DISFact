import DISFact.Graphs.PairChainNest
import DISFact.Regions.Approximator
import DISFact.Assembly.CtGraphs
import DISFact.Graphs.TargetGluonD

/-!
# Check: the `ctQuark` handbag region `{target, ctQuark}` has a chain (B61 option (a))

The `ctQuark` handbag [R.15a.3.c3] (vertices `0` target, `1`, `2` currents, `3` `ctQuark`) has the
region `A = {0, 3}`, whose left quark attachment is the line `ctQuark → photon` (`A` end `6`), not a
target line. Its region term [RG.11.d8] carries the projection `.quark 6 1`. Before the extension
of B61 (a) to any attachment line, [GE.E24u] gave it no chain (`d`-dimensional value `0`); now the
chain is `[0, 6, 2, 4]` with cut positions `[(1, 3)]`, evaluated by [GE.E26e]. The same holds for
the right `ctQuark` handbag and for the `k = 1` target-gluon graph [GE.15.tg0] with `A = {target,
qqg}` (the projection on the line photon → `qqg`; the target gluon stays inside `A`).
-/

namespace DISFact

namespace GE

variable {nf : ℕ}

/-- **[GE.15.pex1]** The quark attachments [RG.11.d9] of `A = {0, 3}` in the `ctQuark` handbag:
`6` (the `ctQuark` end of the line `ctQuark → photon`, left) and `1` (the right target leg). -/
theorem ctQuarkLeft_quarkAttach (f : Fin nf) :
    quarkAttach (CtGraphs.ctQuarkLeft f) {0, 3} true = {6} ∧
      quarkAttach (CtGraphs.ctQuarkLeft f) {0, 3} false = {1} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    simp [CutGraph.isQuarkLike]

/-- **[GE.15.pex2]** The region term of `A = {0, 3}` in the `ctQuark` handbag is the single term
with the quark pair projection `.quark 6 1` (`A` ends, Q-B61-ends (a)). -/
theorem ctQuarkLeft_approxTerm (f : Fin nf) (t : Term (CtGraphs.ctQuarkLeft f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2⟩ := ctQuarkLeft_quarkAttach f
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[GE.15.pex3] The region `{target, ctQuark}` term has a chain** (B61 option (a), extension
to any attachment line): for a DIS base term of the `ctQuark` handbag, every term of
`approxTerm {0, 3}` has the chain [GE.E24u] `[0, 6, 2, 4]`, is not a target-line projection
[GE.E24y], and has the cut positions `[(1, 3)]` [GE.E24y3]; so [GE.E26c] evaluates it by [GE.E26e]
(old: no chain, `d`-dimensional value `0`). -/
theorem pairChain_ctQuarkLeft_approxTerm (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (CtGraphs.ctQuarkLeft f)) :
    ∀ u ∈ (approxTerm {0, 3} (Term.base k R)).support,
      pairChain u = some [0, 6, 2, 4] ∧ pairOnTargets [0, 6, 2, 4] u.pairProj = false ∧
        pairCuts [0, 6, 2, 4] u.pairProj = some [(1, 3)] := by
  intro u hu
  rw [ctQuarkLeft_approxTerm, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have hc0 : openChain (Term.base k R) = some [0, 6, 2, 4] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk]
  have hc : openChain { addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R)))) with pairProj := [] } =
        some [0, 6, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))).pairProj = [.quark 6 1] := rfl
  have hcut : pairCuts (Γ := CtGraphs.ctQuarkLeft f) [0, 6, 2, 4] [.quark 6 1] =
      some [(1, 3)] := by
    rw [pairCuts_singleton]
    rfl
  refine ⟨pairChain_of_pairCuts _ _ [(1, 3)] hc (hp ▸ hcut), ?_, hp ▸ hcut⟩
  rw [hp]
  rfl

/-- **[GE.15.pex4]** The quark attachments [RG.11.d9] of `A = {0, 3}` in the right `ctQuark` handbag [R.15a.3.c4]:
`0` (the left target leg) and `7` (the `ctQuark` end of the line `photon → ctQuark`, right). -/
theorem ctQuarkRight_quarkAttach (f : Fin nf) :
    quarkAttach (CtGraphs.ctQuarkRight f) {0, 3} true = {0} ∧
      quarkAttach (CtGraphs.ctQuarkRight f) {0, 3} false = {7} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    simp [CutGraph.isQuarkLike]

/-- **[GE.15.pex5]** The region term of `A = {0, 3}` in the right `ctQuark` handbag is the single term
with the quark pair projection `.quark 0 7` (`A` ends, Q-B61-ends (a)). -/
theorem ctQuarkRight_approxTerm (f : Fin nf) (t : Term (CtGraphs.ctQuarkRight f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2⟩ := ctQuarkRight_quarkAttach f
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[GE.15.pex6] The region `{target, ctQuark}` term has a chain** (B61 option (a), extension
to any attachment line): for a DIS base term of the right `ctQuark` handbag, every term of
`approxTerm {0, 3}` has the chain [GE.E24u] `[0, 2, 4, 6]`, is not a target-line projection
[GE.E24y], and has the cut positions `[(0, 2)]` [GE.E24y3]; so [GE.E26c] evaluates it by [GE.E26e]
(old: no chain, `d`-dimensional value `0`). -/
theorem pairChain_ctQuarkRight_approxTerm (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (CtGraphs.ctQuarkRight f)) :
    ∀ u ∈ (approxTerm {0, 3} (Term.base k R)).support,
      pairChain u = some [0, 2, 4, 6] ∧ pairOnTargets [0, 2, 4, 6] u.pairProj = false ∧
        pairCuts [0, 2, 4, 6] u.pairProj = some [(0, 2)] := by
  intro u hu
  rw [ctQuarkRight_approxTerm, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have hc0 : openChain (Term.base k R) = some [0, 2, 4, 6] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk]
  have hc : openChain { addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R)))) with pairProj := [] } =
        some [0, 2, 4, 6] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : (addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))).pairProj = [.quark 0 7] := rfl
  have hcut : pairCuts (Γ := CtGraphs.ctQuarkRight f) [0, 2, 4, 6] [.quark 0 7] =
      some [(0, 2)] := by
    rw [pairCuts_singleton]
    rfl
  refine ⟨pairChain_of_pairCuts _ _ [(0, 2)] hc (hp ▸ hcut), ?_, hp ▸ hcut⟩
  rw [hp]
  rfl

/-- **[GE.15.pex7]** The quark attachments [RG.11.d9] of `A = {0, 3}` (target and `qqg`) in the
`k = 1` target-gluon graph [GE.15.tg0]: `0` (the left target leg) and `7` (the `qqg` end of the
line photon → `qqg`, right); the target gluon line `2`–`8` is inside `A`. -/
theorem tgGluonGraph_quarkAttach (f : Fin nf) :
    quarkAttach (tgGluonGraph f) {0, 3} true = {0} ∧
      quarkAttach (tgGluonGraph f) {0, 3} false = {7} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    simp [CutGraph.isQuarkLike]

/-- **[GE.15.pex8]** The region term of `A = {target, qqg}` in [GE.15.tg0] is the single term
with the quark pair projection `.quark 0 7`. -/
theorem tgGluonGraph_approxTerm (f : Fin nf) (t : Term (tgGluonGraph f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨h1, h2⟩ := tgGluonGraph_quarkAttach f
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[GE.15.pex9] The region `{target, qqg}` term of the `k = 1` target-gluon graph has a
chain** (B61 option (a), extension to any attachment line; requested for [R.15c.1] at `k = 1`):
every term of `approxTerm {0, 3}` of a DIS base term of [GE.15.tg0] has the chain [GE.E24u]
`[0, 4, 6, 9]`, is not a target-line projection [GE.E24y], and has the cut positions `[(0, 2)]`
[GE.E24y3]; so [GE.E26c] evaluates it by [GE.E26e] (old: `d`-dimensional value `0`). -/
theorem pairChain_tgGluonGraph_approxTerm (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (tgGluonGraph f)) :
    ∀ u ∈ (approxTerm {0, 3} (Term.base k R)).support,
      pairChain u = some [0, 4, 6, 9] ∧ pairOnTargets [0, 4, 6, 9] u.pairProj = false ∧
        pairCuts [0, 4, 6, 9] u.pairProj = some [(0, 2)] := by
  intro u hu
  rw [tgGluonGraph_approxTerm, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have hc : openChain { addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R)))) with pairProj := [] } =
        some [0, 4, 6, 9] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans (openChain_tgGluonGraph f k hk R)
  have hp : (addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))).pairProj = [.quark 0 7] := rfl
  have hcut : pairCuts (Γ := tgGluonGraph f) [0, 4, 6, 9] [.quark 0 7] = some [(0, 2)] := by
    rw [pairCuts_singleton]
    rfl
  refine ⟨pairChain_of_pairCuts _ _ [(0, 2)] hc (hp ▸ hcut), ?_, hp ▸ hcut⟩
  rw [hp]
  rfl

end GE

end DISFact
