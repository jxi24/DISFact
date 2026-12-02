import DISFact.Graphs.FeynmanRules

/-!
# Chapter 3 — Feynman graphs: Wilson lines

The PDF operator contains a light-like Wilson line `W` along the minus direction (blueprint
"Parton density"). In Feynman graphs it becomes a chain of eikonal propagators and
eikonal–gluon vertices (`VertexKind.eikonalG`), running from the operator vertex on one side
of the cut, through the cut at infinity, to the operator vertex on the other side.

**Convention (decided, `NOTES/questions.md` Q7):** future-pointing lines; with the FeynRules
convention `D_μ = ∂_μ − i g_s T^a A^a_μ` (Q4), `W(y,x) = P exp(+i g_s ∫_x^y dz·A^a T^a)`. Left of
the cut the eikonal vertex is `+i g_s T^a n^μ` and the propagator `i/(n·p + i0)`, with `p` flowing
along the line toward `∞`; right of the cut, the complex conjugates. The `+i0` is the limit
`δ → 0⁺` of `eikonalDenom`.
-/

namespace DISFact

/-- **[G.39] Wilson-line direction** `n = (0, 1, 0_T)` (light-like, minus direction). -/
def wilsonDir : LC := ⟨0, 1, 0⟩

/-- **[G.40] Eikonal denominator** `n·k + iδ` with regulator `δ > 0` (the `+i0` prescription is the
limit `δ → 0⁺`). -/
noncomputable def eikonalDenom (n k : LC) (δ : ℝ) : ℂ := (n.dot k : ℂ) + Complex.I * δ

/-- **[G.41]** `n·k` for `n = wilsonDir` picks out the plus component. -/
theorem dot_wilsonDir (k : LC) : wilsonDir.dot k = k.plus := by
  simp [wilsonDir, LC.dot]

end DISFact
