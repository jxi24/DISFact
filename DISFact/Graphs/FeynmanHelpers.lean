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

* the bare coupling `g₀ = μ^ε Z_g g(μ)` (Q3, amended 2026-12-03, B20 (a)): each `g_s²` of a loop
  or of an emission carries `μ^{2ε}` ([H.1]); at one loop `Z_g = 1`; the MS-bar factor `S_ε` sits
  in the counterterms and `Z^{(j)}` (Q8, H2);
* `∫ dᵈl/(2π)ᵈ` per loop (Q4), with the coupling factor `(g_s/4π)²` stripped off (Q-D6): the
  measure contributes `(4π)²/(2π)^{4−2ε}` per loop ([H.2]);
* the transverse dimension `d − 2 = 2 − 2ε` in which `D` acts ([H.3], decision B11);
* the color group SU(3) (Q17): `C_F = 4/3` ([H.4]);
* the counterterm Feynman rules (Q-H1): [H.5], [H.6].
-/

namespace DISFact

namespace FR

open Complex

/-- **[H.1] Bare-coupling factor per `g_s²`** (`NOTES/questions.md` Q3, amended 2026-12-03,
`NOTES/blockers.md` B20 (a)): with `g₀ = μ^ε Z_g g(μ)` and `Z_g = 1 + O(a_s)`, a one-loop `g₀²`
is `g²(μ) μ^{2ε}`. (Old: `μ^{2ε}/S_ε`, from `g₀ = μ^ε S_ε^{−1/2} Z_g g`; with the `S_ε^j` × pole
counterterms of Q8 that counted `S_ε` twice.) Counterterm vertices carry no such factor. -/
noncomputable def couplingSqFactor (μ : ℝ) (ε : ℂ) : ℂ :=
  (μ : ℂ) ^ (2 * ε)

/-- **[H.1a] Bare-coupling factor for `n` powers of `g_s`** (B20 (a): `g₀ = μ^ε Z_g g(μ)`, so each
`g_s` carries `μ^ε`): `μ^{n ε}`. Unlike `couplingSqFactor ^ (n / 2)` it is right for odd `n`
(e.g. a 3-leg target blob with an extra gluon, Agent H's review of #24). Counterterm vertices carry
no such factor ([H.1]); [GE.15d] uses `gPower − 2 Σ j_v` on counterterm graphs ([GE.E14s]).

**All-orders:** `Z_g = 1` at one loop; check that counterterm vertices and `couplingPow` cover
higher orders (#58). -/
noncomputable def couplingFactor (μ : ℝ) (ε : ℂ) (n : ℕ) : ℂ :=
  (μ : ℂ) ^ ((n : ℂ) * ε)

/-- **[H.1b]** For even `n` it is the `n/2`-th power of [H.1]. -/
theorem couplingFactor_two_mul (μ : ℝ) (ε : ℂ) (n : ℕ) :
    couplingFactor μ ε (2 * n) = couplingSqFactor μ ε ^ n := by
  rw [couplingFactor, couplingSqFactor, ← cpow_nat_mul]
  congr 1
  push_cast
  ring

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

/-- **[H.5] Counterterm Feynman rules** (`NOTES/questions.md` Q-H1, decided by the project lead,
2026-12-03), kept in one place. `ctQuark f j` is the vertex of `δ₂ ψ̄ i∂̸ ψ` with
`δ₂ = ct (ctQuark f j)`: Feynman rule `+i δ₂ p̸`, so its contribution to the coefficient of `p̸` in
`Σ` (with `−iΣ` = 1PI) is `−δ₂`. No `μ^{2ε}/S_ε` factor. -/
def ctQuarkSigma (δ₂ : ℂ) : ℂ := -δ₂

/-- **[H.6] Current counterterm vertex, relative to the tree current vertex** (Q-H1):
`ctCurrent f j` has Feynman rule `+i e Q_f δ₁ γ^μ` with `δ₁ = ct (ctCurrent f j)`, i.e. `δ₁` times the tree vertex
`+i e Q_f γ^μ` (Q4). No `μ^{2ε}/S_ε` factor. -/
def ctCurrentFactor (δ₁ : ℂ) : ℂ := δ₁

end FR

end DISFact
