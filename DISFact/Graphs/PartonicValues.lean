import DISFact.Graphs.PartonicEval

namespace DISFact

/-- **[G.37] Regulated value of a DIS cut graph on an on-shell massless partonic
target** `a` (the target blob replaced by external parton `a` states, spin and color averaged),
used to define the coefficient functions. It is a distribution in the momentum fraction `z`
(`δ(1 − z)`, plus-distributions and a regular part), hence `CoeffFn`-valued, with no `z`
argument (decision Q-D5, 2026-12-02). Coefficient of `(g_s/4π)^{gPower Γ}`, with the labelling
factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6, 2026-12-02).

At tree level the external pair fixes the incoming momentum and the cut puts `z = 1`.
The spin and colour averaged Born weights are `e_f²/2` for `F₁` and `e_f²` for `F₂` at
the endpoint (Q9, Q-G5, B26). The order-two branches use the amputated
evaluator, including the antiquark branch with the B49 cut rule.
For `F₂` the value is the partonic `F̂₂(z)/z`, the coefficient of `F₂/x` (old: `F̂₂(z)`; B120 item 1 (A),
project lead 2026-12-23; the tree term at `z = 1` is the same).
Orders above two are outside the scope and get the value 0 (not a computed value).
Old → new (#260, project lead 2026-12-26): orders above two `sorry` → `0`. -/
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
  else if Γ.g.gPower = 2 then
    PartonicEval.disOneLoop th D ct a Γ i Q μ ε
  else 0

/-- **[G.38] Regulated value of a PDF cut graph for parton `b` in partonic target
`a`**, a distribution in the momentum fraction `z`, hence `CoeffFn`-valued with no `z` argument
(decision Q-D5, 2026-12-02; the tree-level value is `δ(1 − z)`). Coefficient of
`(g_s/4π)^{gPower Γ}`, with the labelling factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6,
2026-12-02).

The tree operator fixes the momentum fraction to one on the matching external state.
The order-two branches keep the continued loop integrals explicit (B41).
The mixed antiquark channels use the physical spectator slash (B49).
For a gluon in a gluon at order two the value is 0: every order-two graph of a massless
on-shell gluon target is scaleless, so 0 is the derived value there.
Orders above two are outside the scope and get the value 0 (not a computed value).
The external field counterterm is counted in the order-two sum.
Old → new (#260, project lead 2026-12-26): gluon in gluon at order two `sorry` → `0`;
orders above two `sorry` → `0`. -/
noncomputable def partonicPDFValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (Γ : CutGraph th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  open Classical in
  if Γ.g.gPower = 0 then
    if a = b ∧ Γ.IsPDF b ∧ partonicTreeLegs Γ a then partonicTreeDelta Γ 1 else 0
  else if Γ.g.gPower = 2 then
    match b with
    | .quark _ | .antiquark _ => PartonicEval.fermionPDFOneLoop th D ct a b Γ μ ε
    | .gluon =>
      match a with
      | .quark _ | .antiquark _ => PartonicEval.linearGluonPDF th D ct a Γ μ ε
      | .gluon => 0
  else 0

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

/-- **[G.37.E34]** Sum the three components of finitely many labelled graph
values. The separately counted order-two residue contributes at the endpoint. -/
noncomputable def sumWithResidue {nf : ℕ}
    (graphs : Finset (CutGraph nf)) (value : CutGraph nf → CoeffFn)
    (born : Finset (CutGraph nf)) (residue : CutGraph nf → CoeffFn) : CoeffFn :=
  ⟨(∑ Γ ∈ graphs, (value Γ).delta) + (∑ Γ ∈ born, (residue Γ).delta),
    fun z => ∑ Γ ∈ graphs, (value Γ).plus z,
    fun z => ∑ Γ ∈ graphs, (value Γ).reg z⟩

end PartonicEval

/-- **[G.37.E35]** The order-two partonic DIS coefficient. B42 and B44 put
the external residue on the order-zero labelled graphs. -/
noncomputable def partonicDISOrderTwo (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) : CoeffFn :=
  let value := fun Γ => partonicDISValue th D ct a Γ i Q μ ε
  PartonicEval.sumWithResidue (disGraphs th.nf 2) value (disGraphs th.nf 0)
    (fun Γ => PartonicEval.treeResidue ct a ε (value Γ))

/-- **[G.38.E8]** The order-two partonic PDF coefficient, with the residue
of the order-zero labelled graphs included once, and the field counterterm `+δ₂` of the operator's
bare quark fields on the order-zero graphs, as in [H2.d3] `pdfBare`. For a quark in a quark the two
cancel. Old → new (B120 item 2 (A), project lead 2026-12-23): residue → residue plus
[H2.d3a] `pdfFieldCt` times the order-zero value. -/
noncomputable def partonicPDFOrderTwo (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a b : Parton th.nf) (μ : ℝ) (ε : ℂ) : CoeffFn :=
  let value := fun Γ => partonicPDFValue th D ct a b Γ μ ε
  PartonicEval.sumWithResidue (pdfGraphs th.nf b 2) value (pdfGraphs th.nf b 0)
    (fun Γ => ⟨(PartonicEval.treeResidue ct a ε (value Γ)).delta + pdfFieldCt ct b ε * (value Γ).delta,
      0, 0⟩)

end DISFact
