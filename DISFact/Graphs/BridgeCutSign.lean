import DISFact.Graphs.BridgeColor
import DISFact.Regions.Examples

/-!
# The cut slash of the `d = 4` and `d`-dimensional quark lines agree ([R.15c.1], B61, B49)

On a cut quark line the four-dimensional [GE.E10a] and the `d`-dimensional [GE.E22] both slash
the positive-energy momentum of the left half-edge [GE.E14f] (B49 decision 2026-12-08 for
[GE.E22], extended to [GE.E10a] by the project lead 2026-12-13). Before the extension [GE.E10a]
slashed the outgoing-quark momentum `propMom ho`, which differs by a sign when the fermion flow
crosses the cut from right to left (antiquark targets). Example: the order-zero antiquark handbag
([H.B1]), whose single chain is `[1, 5, 3]` and whose cut line is `2`–`5`.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

/-- **[R.15c.1.h144] The antiquark handbag:** the handbag [G.43] with the fermion flow reversed
(the same graph as the private one of [H.B1]). -/
abbrev antiHandbagB (f : Fin nf) : CutGraph nf :=
  ⟨{ (handbag f).g with field := fun h => ((handbag f).g.field h).dual }, (handbag f).side⟩

/-- **[R.15c.1.h145] The fermion-flow momentum on the antiquark cut line** is minus the
positive-energy one: `propMom 5 = −propMom 2` ([GE.6]). This is the sign that [GE.E10a] carried
before the B49 extension (project lead 2026-12-13). -/
theorem antiHandbag_flow_mom (f : Fin nf) (k : Kin nf) (S : MomentumRouting (antiHandbagB f))
    (L : FullLoop (antiHandbagB f)) :
    (Term.base k S).propMom 5 L = lcNeg ((Term.base k S).propMom 2 L) := by
  have hl : S.loopCoeff 5 = -S.loopCoeff 2 := S.pair_loop 2
  have hq : S.qCoeff 5 = -S.qCoeff 2 := S.pair_q 2
  simp [Term.propMom, Term.base, MomSub.id_apply, lineMomentum, hl, hq,
    zlin, lcAdd, lcNeg, lcZsmul, Finset.sum_neg_distrib]
  exact ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩

/-- **[R.15c.1.h144] Equal cut slashes at `d = 4`** (old: opposite slashes, before the B49
extension to [GE.E10a], project lead 2026-12-13): on the cut line of the antiquark handbag the
four-dimensional quark line [GE.E10a] is `p̸` with `p` the positive-energy momentum of the left
half-edge `2`, and the `d`-dimensional line [GE.E22] is the same slash (`momLine` at `2`; at the
hard split `⟨0, L, 0, true⟩` its `l̸_T` coefficient is that of `dir = 0`). -/
theorem antiHandbag_cut_slash (f : Fin nf) (k : Kin nf) (S : MomentumRouting (antiHandbagB f))
    (L : FullLoop (antiHandbagB f)) (η : ℝ) :
    quarkLineMat (Term.base k S) L η 5 = D4.γ (cvec ((Term.base k S).propMom 2 L)) ∧
    quarkLineD (Term.base k S) ⟨0, L, 0, true⟩ η 5 =
      momLine (Term.base k S) ⟨0, L, 0, true⟩ 2 ((Term.base k S).propMom 2 L) := by
  constructor
  · unfold quarkLineMat
    simp (config := {decide := true}) [Term.base, Canon.isCut]
  · let slash := momLine (Term.base k S) ⟨0, L, 0, true⟩ 2 ((Term.base k S).propMom 2 L)
    change fmul (matLine 1) (fmul slash (matLine 1)) = slash
    simp [slash, matLine, fone, fmul, momLine]

end GE

end DISFact
