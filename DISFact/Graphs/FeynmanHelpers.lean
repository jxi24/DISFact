import DISFact.Renorm.MSbar
import DISFact.DimReg.WilsonAxioms
import DISFact.DimReg.Endpoint
import DISFact.Foundations.Color

/-!
# Chapter 3 — Shared Feynman-rule helpers for the graph values (G.34–G.38)

Normalization factors shared by the graph values of `DISFact/Graphs/FeynmanRules.lean`. They are
kept in one place so that `disGraphValue` [G.34], `quarkSelfEnergy` [G.34a], `pdfGraphValue`
[G.36], `partonicDISValue` [G.37] and `partonicPDFValue` [G.38] use the same conventions
(`NOTES/questions.md` Q3, Q4, Q8, Q-D6, Q17):

* the bare coupling `g₀ = μ^ε S_ε^{−1/2} Z_g g(μ)` (Q3, Collins): each `g_s²` of a loop or of an
  emission carries `μ^{2ε}/S_ε` ([H.1]); at one loop `Z_g = 1`;
* `∫ dᵈl/(2π)ᵈ` per loop (Q4), with the coupling factor `(g_s/4π)²` stripped off (Q-D6): the
  measure contributes `(4π)²/(2π)^{4−2ε}` per loop ([H.2]);
* the transverse dimension `d − 2 = 2 − 2ε` in which `D` acts ([H.3], decision B11);
* the color group SU(3) (Q17): `C_F = 4/3` ([H.4]).
-/

namespace DISFact

namespace FR

open Complex

/-- **[H.1] Bare-coupling factor per `g_s²`** (`NOTES/questions.md` Q3, Q8): with
`g₀ = μ^ε S_ε^{−1/2} Z_g g(μ)` and `Z_g = 1 + O(a_s)`, a one-loop `g₀²` is `g²(μ) μ^{2ε}/S_ε`.
Counterterm vertices (field renormalization) carry no such factor. -/
noncomputable def couplingSqFactor (μ : ℝ) (ε : ℂ) : ℂ :=
  (μ : ℂ) ^ (2 * ε) / msbarFactor ε

/-- **[H.2] Loop-measure factor** `(4π)²/(2π)^{4−2ε}`: one `∫ dᵈl/(2π)ᵈ` (Q4) at `d = 4 − 2ε`,
for the coefficient of `(g_s/4π)²` (decision Q-D6, 2026-12-02). -/
noncomputable def loopFactor (ε : ℂ) : ℂ :=
  (4 * Real.pi : ℂ) ^ 2 / (2 * Real.pi : ℂ) ^ (4 - 2 * ε)

/-- **[H.3] Transverse dimension** `d − 2 = 2 − 2ε`, the total Euclidean dimension in which the
dim-reg functional `D` acts on transverse loop integrals (decision B11, 2026-12-02: no Wick
rotation, only the transverse integral is continued). -/
def transverseDim (ε : ℂ) : ℂ := 2 - 2 * ε

/-- **[H.4] Fundamental Casimir** `C_F = 4/3` of the gauge group SU(3) (decision Q17). -/
noncomputable def CF : ℂ := ((colorCF 3 : ℚ) : ℂ)

/-- **[H.4a]** `C_F = 4/3`. -/
theorem CF_eq : CF = 4 / 3 := by
  rw [CF, colorCF_three]; push_cast; ring

end FR

end DISFact
