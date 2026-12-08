import DISFact.Graphs.PartonicEval

namespace DISFact

/-- **[G.37] TODO-def. Regulated value of a DIS cut graph on an on-shell massless partonic
target** `a` (the target blob replaced by external parton `a` states, spin and color averaged),
used to define the coefficient functions. It is a distribution in the momentum fraction `z`
(`δ(1 − z)`, plus-distributions and a regular part), hence `CoeffFn`-valued, with no `z`
argument (decision Q-D5, 2026-12-02). Coefficient of `(g_s/4π)^{gPower Γ}`, with the labelling
factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6, 2026-12-02).

At tree level the external pair fixes the incoming momentum and the cut puts `z = 1`.
The spin and colour averaged Born weights are `e_f²/2` for `F₁` and `e_f²` for `F₂` at
the endpoint (Q9, Q-G5, B26). Higher orders need the partonic evaluator (B41). -/
noncomputable def partonicDISValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if Γ.g.gPower = 0 then
    if Γ.IsDIS ∧ partonicTreeLegs Γ a then
      match a with
      | .quark f | .antiquark f =>
        partonicTreeDelta Γ (((th.charge f : ℝ) : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))
      | .gluon => 0
    else 0
  else sorry

/-- **[G.38] TODO-def. Regulated value of a PDF cut graph for parton `b` in partonic target
`a`**, a distribution in the momentum fraction `z`, hence `CoeffFn`-valued with no `z` argument
(decision Q-D5, 2026-12-02; the tree-level value is `δ(1 − z)`). Coefficient of
`(g_s/4π)^{gPower Γ}`, with the labelling factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6,
2026-12-02).

The tree operator fixes the momentum fraction to one on the matching external state.
At higher orders scalelessness must be derived for the loop terms in the partonic evaluator
(B41). Q-G1 also calls for the external field counterterm contribution. -/
noncomputable def partonicPDFValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if Γ.g.gPower = 0 then
    if a = b ∧ Γ.IsPDF b ∧ partonicTreeLegs Γ a then partonicTreeDelta Γ 1 else 0
  else sorry

namespace PartonicEval

/-- **[G.37.E8]** The single-cut DIS value agrees with the existing tree branch. -/
theorem disTree_eq (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ)
    (h : Γ.g.gPower = 0) :
    disTree th a Γ i = partonicDISValue th D ct a Γ i Q μ ε := by
  classical
  unfold disTree partonicDISValue
  simp only [h, ite_true]
  by_cases hlegs : Γ.IsDIS ∧ partonicTreeLegs Γ a
  · cases a <;> cases i <;> norm_num [hlegs]
  · simp [hlegs]

/-- **[G.37.E10]** The tree PDF measurement agrees with the existing endpoint
term for any positive incoming plus momentum. -/
theorem pdfTree_eq (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (Pplus μ : ℝ) (ε : ℂ)
    (hP : 0 < Pplus) (h : Γ.g.gPower = 0) :
    pdfTree a b Γ Pplus = partonicPDFValue th D ct a b Γ μ ε := by
  classical
  have hP' : (Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  simp [pdfTree, partonicPDFValue, h, hP']

end PartonicEval

end DISFact
