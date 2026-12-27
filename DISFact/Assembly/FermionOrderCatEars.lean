import DISFact.Assembly.UVCancelCatEars
import DISFact.Assembly.UVCatEarsOrdinary
import DISFact.Assembly.UVCatEarsTreeBridge
import DISFact.Graphs.FermionOrder

/-!
# Ordering sign of the cat's-ears graphs (Q-IDFERM (a))

Their two open quark chains join neighbouring slots, so they do not cross.
-/

namespace DISFact.GE

open DISFact.CtGraphs

variable {nf : ℕ}

/-- **[GE.E11w1]** The two open chains of `catEarsFGCut1`: slots `0`–`1` and `2`–`3`. -/
theorem legChains_catEarsFGCut1 (f g : Fin nf) : legChains (Γ := catEarsFGCut1 f g) (0 : Fin 3) =
    [((0 : Fin 8), (1 : Fin 8)), ((2 : Fin 8), (3 : Fin 8))] := by
  have h0 : signNext (Γ := catEarsFGCut1 f g) (0 : Fin 8) = some (4 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h4 : signNext (Γ := catEarsFGCut1 f g) (4 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h2 : signNext (Γ := catEarsFGCut1 f g) (2 : Fin 8) = some (6 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h6 : signNext (Γ := catEarsFGCut1 f g) (6 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have e0 : signEnd (Γ := catEarsFGCut1 f g) 8 (0 : Fin 8) = (4 : Fin 8) := by
    simp only [signEnd, h0, h4]
  have e2 : signEnd (Γ := catEarsFGCut1 f g) 8 (2 : Fin 8) = (6 : Fin 8) := by
    simp only [signEnd, h2, h6]
  have hl : hList (catEarsFGCut1 f g) (0 : Fin 3) = [(0 : Fin 8), 1, 2, 3] := by
    simp [hList, List.finRange_succ]
  unfold legChains
  rw [hl]
  simp [List.filter_cons, e0, e2]

/-- **[GE.E11w1a]** The chains of `catEarsFGCut1` do not cross: ordering sign `+1`. -/
theorem fermionOrderSign_catEarsFGCut1 (f g : Fin nf) (t : Term (catEarsFGCut1 f g))
    (he : targetFactorEdges t (0 : Fin 3) = [(0 : Fin 8), 1, 2, 3]) :
    fermionOrderSign t (0 : Fin 3) = 1 := by
  have hx : chainCrossings [(0 : Fin 8), 1, 2, 3]
      [((0 : Fin 8), (1 : Fin 8)), ((2 : Fin 8), (3 : Fin 8))] = 0 := by decide
  unfold fermionOrderSign
  rw [he, legChains_catEarsFGCut1]
  exact (congrArg (fun n => (-1 : ℂ) ^ n) hx).trans (pow_zero _)

/-- **[GE.E11w2]** The two open chains of `catEarsVertexLeftFG`: slots `0`–`1` and `2`–`3`. -/
theorem legChains_catEarsVertexLeftFG (f g : Fin nf) : legChains (Γ := catEarsVertexLeftFG f g) (0 : Fin 5) =
    [((0 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14))] := by
  have h0 : signNext (Γ := catEarsVertexLeftFG f g) (0 : Fin 14) = some (8 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h8 : signNext (Γ := catEarsVertexLeftFG f g) (8 : Fin 14) = some (4 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h4 : signNext (Γ := catEarsVertexLeftFG f g) (4 : Fin 14) = some (11 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h11 : signNext (Γ := catEarsVertexLeftFG f g) (11 : Fin 14) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h2 : signNext (Γ := catEarsVertexLeftFG f g) (2 : Fin 14) = some (6 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h6 : signNext (Γ := catEarsVertexLeftFG f g) (6 : Fin 14) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have e0 : signEnd (Γ := catEarsVertexLeftFG f g) 14 (0 : Fin 14) = (11 : Fin 14) := by
    simp only [signEnd, h0, h8, h4, h11]
  have e2 : signEnd (Γ := catEarsVertexLeftFG f g) 14 (2 : Fin 14) = (6 : Fin 14) := by
    simp only [signEnd, h2, h6]
  have hl : hList (catEarsVertexLeftFG f g) (0 : Fin 5) = [(0 : Fin 14), 1, 2, 3] := by
    simp [hList, List.finRange_succ]
  unfold legChains
  rw [hl]
  simp [List.filter_cons, e0, e2]

/-- **[GE.E11w2a]** The chains of `catEarsVertexLeftFG` do not cross: ordering sign `+1`. -/
theorem fermionOrderSign_catEarsVertexLeftFG (f g : Fin nf) (t : Term (catEarsVertexLeftFG f g))
    (he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 14), 1, 2, 3]) :
    fermionOrderSign t (0 : Fin 5) = 1 := by
  have hx : chainCrossings [(0 : Fin 14), 1, 2, 3]
      [((0 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14))] = 0 := by decide
  unfold fermionOrderSign
  rw [he, legChains_catEarsVertexLeftFG]
  exact (congrArg (fun n => (-1 : ℂ) ^ n) hx).trans (pow_zero _)

/-- **[GE.E11w3]** The two open chains of `catEarsVertexRightFG`: slots `0`–`1` and `2`–`3`. -/
theorem legChains_catEarsVertexRightFG (f g : Fin nf) : legChains (Γ := catEarsVertexRightFG f g) (0 : Fin 5) =
    [((0 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14))] := by
  have h0 : signNext (Γ := catEarsVertexRightFG f g) (0 : Fin 14) = some (4 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h4 : signNext (Γ := catEarsVertexRightFG f g) (4 : Fin 14) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h2 : signNext (Γ := catEarsVertexRightFG f g) (2 : Fin 14) = some (8 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h8 : signNext (Γ := catEarsVertexRightFG f g) (8 : Fin 14) = some (6 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h6 : signNext (Γ := catEarsVertexRightFG f g) (6 : Fin 14) = some (11 : Fin 14) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h11 : signNext (Γ := catEarsVertexRightFG f g) (11 : Fin 14) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have e0 : signEnd (Γ := catEarsVertexRightFG f g) 14 (0 : Fin 14) = (4 : Fin 14) := by
    simp only [signEnd, h0, h4]
  have e2 : signEnd (Γ := catEarsVertexRightFG f g) 14 (2 : Fin 14) = (11 : Fin 14) := by
    simp only [signEnd, h2, h8, h6, h11]
  have hl : hList (catEarsVertexRightFG f g) (0 : Fin 5) = [(0 : Fin 14), 1, 2, 3] := by
    simp [hList, List.finRange_succ]
  unfold legChains
  rw [hl]
  simp [List.filter_cons, e0, e2]

/-- **[GE.E11w3a]** The chains of `catEarsVertexRightFG` do not cross: ordering sign `+1`. -/
theorem fermionOrderSign_catEarsVertexRightFG (f g : Fin nf) (t : Term (catEarsVertexRightFG f g))
    (he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 14), 1, 2, 3]) :
    fermionOrderSign t (0 : Fin 5) = 1 := by
  have hx : chainCrossings [(0 : Fin 14), 1, 2, 3]
      [((0 : Fin 14), (1 : Fin 14)), ((2 : Fin 14), (3 : Fin 14))] = 0 := by decide
  unfold fermionOrderSign
  rw [he, legChains_catEarsVertexRightFG]
  exact (congrArg (fun n => (-1 : ℂ) ^ n) hx).trans (pow_zero _)

/-- **[GE.E11w4]** The two open chains of `catEarsCtCurrentLeftFG`: slots `0`–`1` and `2`–`3`. -/
theorem legChains_catEarsCtCurrentLeftFG (f g : Fin nf) : legChains (Γ := catEarsCtCurrentLeftFG f g) (0 : Fin 3) =
    [((0 : Fin 8), (1 : Fin 8)), ((2 : Fin 8), (3 : Fin 8))] := by
  have h0 : signNext (Γ := catEarsCtCurrentLeftFG f g) (0 : Fin 8) = some (4 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h4 : signNext (Γ := catEarsCtCurrentLeftFG f g) (4 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h2 : signNext (Γ := catEarsCtCurrentLeftFG f g) (2 : Fin 8) = some (6 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h6 : signNext (Γ := catEarsCtCurrentLeftFG f g) (6 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have e0 : signEnd (Γ := catEarsCtCurrentLeftFG f g) 8 (0 : Fin 8) = (4 : Fin 8) := by
    simp only [signEnd, h0, h4]
  have e2 : signEnd (Γ := catEarsCtCurrentLeftFG f g) 8 (2 : Fin 8) = (6 : Fin 8) := by
    simp only [signEnd, h2, h6]
  have hl : hList (catEarsCtCurrentLeftFG f g) (0 : Fin 3) = [(0 : Fin 8), 1, 2, 3] := by
    simp [hList, List.finRange_succ]
  unfold legChains
  rw [hl]
  simp [List.filter_cons, e0, e2]

/-- **[GE.E11w5]** The two open chains of `catEarsCtCurrentRightFG`: slots `0`–`1` and `2`–`3`. -/
theorem legChains_catEarsCtCurrentRightFG (f g : Fin nf) : legChains (Γ := catEarsCtCurrentRightFG f g) (0 : Fin 3) =
    [((0 : Fin 8), (1 : Fin 8)), ((2 : Fin 8), (3 : Fin 8))] := by
  have h0 : signNext (Γ := catEarsCtCurrentRightFG f g) (0 : Fin 8) = some (4 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h4 : signNext (Γ := catEarsCtCurrentRightFG f g) (4 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h2 : signNext (Γ := catEarsCtCurrentRightFG f g) (2 : Fin 8) = some (6 : Fin 8) := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have h6 : signNext (Γ := catEarsCtCurrentRightFG f g) (6 : Fin 8) = none := by
    simp [signNext, List.finRange_succ, signStep, uniqElem, isPdfOp]
  have e0 : signEnd (Γ := catEarsCtCurrentRightFG f g) 8 (0 : Fin 8) = (4 : Fin 8) := by
    simp only [signEnd, h0, h4]
  have e2 : signEnd (Γ := catEarsCtCurrentRightFG f g) 8 (2 : Fin 8) = (6 : Fin 8) := by
    simp only [signEnd, h2, h6]
  have hl : hList (catEarsCtCurrentRightFG f g) (0 : Fin 3) = [(0 : Fin 8), 1, 2, 3] := by
    simp [hList, List.finRange_succ]
  unfold legChains
  rw [hl]
  simp [List.filter_cons, e0, e2]

end DISFact.GE
