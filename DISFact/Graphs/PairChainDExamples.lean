import DISFact.Graphs.PairChainD
import DISFact.Graphs.BornCheck
import DISFact.Regions.Approximator

/-!
# Check: the handbag region term is in the scope of [GE.E24u] (B61 option (a))

The handbag [G.43] has the single region `A = {target}` ([RG.ex3]). Its region term
[RG.11.d8] `approxTerm {0} t` carries the quark pair projection on the `H` ends `3`, `4` of the two
target lines. Before B61 (a) its `d`-dimensional pre-integrand was `0` (no chain); now
[GE.E24u] gives it the chain `[0, 2, 4]` of the unprojected handbag ([H.B1]), so [GE.E26]
evaluates it through [GE.E26c].
-/

namespace DISFact

namespace GE

variable {nf : ℕ}

/-- **[GE.15.ppx1]** The quark attachments [RG.11.d9] of `A = {target}` in the handbag: the left
target leg `0` and the right target leg `1`. -/
theorem handbag_quarkAttach (f : Fin nf) :
    quarkAttach (handbag f) {0} true = {0} ∧ quarkAttach (handbag f) {0} false = {1} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;>
    simp [CutGraph.isQuarkLike]

/-- **[GE.15.ppx2]** The handbag region term: `approxTerm {0} t` is the single term
`addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))`: the pair projection
on the `A` ends `0`, `1` of the target lines (Decided by agent after Q-B61-ends (a), project lead
2026-12-09; old statement: `.quark 3 4`, the `H` ends). -/
theorem handbag_approxTerm (f : Fin nf) (t : Term (handbag f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  obtain ⟨h1, h2⟩ := handbag_quarkAttach f
  simp only [approxTerm, h1, h2, Finset.toList_singleton]

/-- **[GE.15.ppx3] The handbag region term has a chain** (B61 option (a)): for a DIS base term of
the handbag, every term of its region term `C_R Γ = approxTerm {0} t` has the pair-projected chain
[GE.E24u] `[0, 2, 4]` (old: no chain, `d`-dimensional value `0`). -/
theorem pairChain_handbag_approxTerm (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) :
    ∀ u ∈ (approxTerm {0} (Term.base k R)).support, pairChain u = some [0, 2, 4] := by
  intro u hu
  rw [handbag_approxTerm, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have hc0 : openChain (Term.base k R) = some [0, 2, 4] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk]
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } = some [0, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  unfold pairChain
  rw [hp]
  simp only
  rw [hc]
  rfl

end GE

end DISFact
