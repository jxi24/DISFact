import DISFact.Graphs.FeynmanRules

/-!
# Chapter 3 — Feynman graphs: Wilson lines

The PDF operator contains a light-like Wilson line `W` along the minus direction (blueprint
"Parton density"). In Feynman graphs it becomes a chain of eikonal propagators and
eikonal–gluon vertices (`VertexKind.eikonalG`), running from the operator vertex on one side
of the cut, through the cut at infinity, to the operator vertex on the other side.

**Convention (pending, `NOTES/questions.md` Q7):** signs and `i`'s of the eikonal Feynman rules
(Collins (2011) §7.?, vertex `−i g t^a n^μ`, propagator `i/(n·k + i0)`), and whether the `+i0`
is kept as a limit or as a principal-value/delta decomposition.
-/

namespace DISFact

/-- **[G.39] Wilson-line direction** `n = (0, 1, 0_T)` (light-like, minus direction). -/
def wilsonDir : LC := ⟨0, 1, 0⟩

/-- **[G.40] Eikonal denominator** `n·k + iδ` with regulator `δ > 0` (the `+i0` prescription is the
limit `δ → 0⁺`). -/
noncomputable def eikonalDenom (n k : LC) (δ : ℝ) : ℂ := (n.dot k : ℂ) + Complex.I * δ

/-- **[G.41] (TODO)** `n·k` for `n = wilsonDir` picks out the plus component. -/
theorem dot_wilsonDir (k : LC) : wilsonDir.dot k = k.plus := by sorry

end DISFact
