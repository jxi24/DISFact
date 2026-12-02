import DISFact.Renorm.PDF

/-!
# Chapter 8 — PDFs and coefficient functions: the coefficient functions

The hard coefficients `C^{(j)}_{i,a}(z; μ_r/Q, μ_f/Q)` (coefficient of `a_s(μ_r)^j`, PDFs
renormalized at `μ_f`) are defined from on-shell partonic targets with subtractions: at `ε ≠ 0`,
`C^{(j)}_{i,a} = F^{(2j)}_{i, partonic a}(μ_r)
  − ∑_{l<j} ∑_b C^{(l)}_{i,b} ⊗ f^{(2(j−l))}_{b/a}(μ_f; μ_r)`,
then `ε → 0`. Coefficients stay indexed by powers of `a_s`; structure functions and PDFs are
indexed by powers of `g_s/(4π) = √a_s` (decision Q-D6, 2026-12-02). Partonic graph values are
`CoeffFn`-valued (decision Q-D5, 2026-12-02). They do not depend on the target, by construction
(the type of `coeff` has no target argument); P4 shows they are the right ones for every target.

**TODO-def:** needs [G.37], [G.38] and the convolution of two `CoeffFn`s at `ε ≠ 0` (partonic
structure functions at fixed `ε` contain `(1−z)^{−1−ε}`, whose expansion produces the plus
distributions). See `NOTES/questions.md` Q15.
-/

namespace DISFact

variable {th : QCDTheory} {D : DimReg}

/-- **[A.1] TODO-def. Coefficient function** `C^{(j)}_{i,a}(z; r_r, r_f)` with `r_r = μ_r/Q` and
`r_f = μ_f/Q`, the coefficient of `a_s(μ_r)^j` (indexed by powers of `a_s`, decision Q-D6,
2026-12-02). -/
noncomputable def coeff (ren : MSbarScheme th D) (j : ℕ) (i : StructFn) (a : Parton th.nf)
    (rr rf : ℝ) : CoeffFn :=
  sorry

/-- **[A.3] (TODO) The coefficient functions are regular** (`CoeffFn.Regular`, Q15). -/
theorem coeff_regular (ren : MSbarScheme th D) (hren : ren.Valid) (j : ℕ) (i : StructFn)
    (a : Parton th.nf) (rr rf : ℝ) : (coeff ren j i a rr rf).Regular := by sorry

/-- **[A.2] (TODO)** At tree level (`a_s^0`, decision Q-D6, 2026-12-02: `coeff` is indexed by
powers of `a_s`) there is no gluon coefficient: `C^{(0)}_{i,g} = 0`. -/
theorem coeff_zero_gluon (ren : MSbarScheme th D) (hren : ren.Valid) (i : StructFn)
    (rr rf : ℝ) :
    coeff ren 0 i .gluon rr rf = 0 := by sorry

end DISFact
