import DISFact.Graphs.BridgeColor
import DISFact.Regions.Examples

/-!
# The `d = 4` bridge fails on antiquark chains: the cut slash ([R.15c.1], B61)

On a cut quark line the four-dimensional [GE.E10a] slashes the momentum `propMom ho` out of the
vertex of the outgoing-quark half-edge `ho`, while [GE.E22] (B49 decision, 2026-12-08) slashes
the positive-energy momentum of the left half-edge. When the fermion flow crosses the cut from
right to left (antiquark targets), the two differ by a sign. Example: the order-zero antiquark
handbag ([H.B1]), whose single chain is `[1, 5, 3]` and whose cut line is `2`–`5`.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

/-- **[R.15c.1.h144] The antiquark handbag:** the handbag [G.43] with the fermion flow reversed
(the same graph as the private one of [H.B1]). -/
abbrev antiHandbagB (f : Fin nf) : CutGraph nf :=
  ⟨{ (handbag f).g with field := fun h => ((handbag f).g.field h).dual }, (handbag f).side⟩

/-- **[R.15c.1.h144] Opposite cut slashes at `d = 4`:** on the cut line of the antiquark handbag
the four-dimensional quark line [GE.E10a] is `−p̸` with `p` the positive-energy momentum of the
left half-edge `2`, while the `d`-dimensional line [GE.E22] is `+p̸` (`momLine` at `2`; at the
hard split `⟨0, L, 0, true⟩` its `l̸_T` coefficient is that of `dir = 0`). -/
theorem antiHandbag_cut_slash (f : Fin nf) (k : Kin nf) (S : MomentumRouting (antiHandbagB f))
    (L : FullLoop (antiHandbagB f)) (η : ℝ) :
    quarkLineMat (Term.base k S) L η 5 = D4.γ (cvec (lcNeg ((Term.base k S).propMom 2 L))) ∧
    quarkLineD (Term.base k S) ⟨0, L, 0, true⟩ η 5 =
      momLine (Term.base k S) ⟨0, L, 0, true⟩ 2 ((Term.base k S).propMom 2 L) := by
  have hm : (Term.base k S).propMom 5 L = lcNeg ((Term.base k S).propMom 2 L) := by
    have hl : S.loopCoeff 5 = -S.loopCoeff 2 := S.pair_loop 2
    have hq : S.qCoeff 5 = -S.qCoeff 2 := S.pair_q 2
    simp [Term.propMom, Term.base, MomSub.id_apply, lineMomentum, hl, hq,
      zlin, lcAdd, lcNeg, lcZsmul, Finset.sum_neg_distrib]
    exact ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩
  constructor
  · rw [← hm]
    unfold quarkLineMat
    simp (config := {decide := true}) [Term.base, Canon.isCut]
  · let slash := momLine (Term.base k S) ⟨0, L, 0, true⟩ 2 ((Term.base k S).propMom 2 L)
    change fmul (matLine 1) (fmul slash (matLine 1)) = slash
    simp [slash, matLine, fone, fmul, momLine]

end GE

end DISFact
