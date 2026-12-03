import DISFact.Graphs.FeynmanHelpers

/-!
# Chapter 8 — One-loop splitting kernel and the expected MS-bar `Z⁽¹⁾_qq` (check targets)

Decision Q-H3 (project lead, 2026-12-03): with `a_s = α_s/(4π)`, evolution in `ln μ²`, and the
renormalized PDF `Z ⊗ f_bare` ([R.13]), the one-loop MS-bar kernel is
`Z⁽¹⁾_qq(z, ε) = −S_ε P⁽⁰⁾_qq(z)/ε` with `P⁽⁰⁾_qq = 2 C_F [(1 + z²)/(1 − z)]₊`. The check that
`ren.Z 1` takes this value (G.38 / textbook checks) is stated once the G.37/G.38 bodies exist
(`evalD` of G's partonic expressions); the oracle `scripts/oracle/real_qg.py` confirms the value.
-/

namespace DISFact

namespace FR

/-- **[H.P1] One-loop quark–quark splitting kernel** `P⁽⁰⁾_qq = 2 C_F [(1 + z²)/(1 − z)]₊`
(coefficient of `a_s`, `d/d ln μ²`; Q-H3). In `CoeffFn` form the plus prescription is the one of
[R.5]: `∫ [g]₊ φ = ∫ g (φ(z) − φ(1))`, so the `δ(1 − z)` coefficient is `0`. -/
noncomputable def P0qq : CoeffFn :=
  ⟨0, fun z => 2 * CF * (1 + (z : ℂ) ^ 2) / (1 - (z : ℂ)), 0⟩

/-- **[H.P2] Expected MS-bar `Z⁽¹⁾_qq`** (Q-H3): `−S_ε P⁽⁰⁾_qq/ε`, componentwise. -/
noncomputable def expectedZ1qq (ε : ℂ) : CoeffFn :=
  ⟨-msbarFactor ε / ε * P0qq.delta, fun z => -msbarFactor ε / ε * P0qq.plus z,
    fun z => -msbarFactor ε / ε * P0qq.reg z⟩

end FR

end DISFact
