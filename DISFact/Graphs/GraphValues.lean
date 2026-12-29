import DISFact.Graphs.GraphExpr

/-!
# Chapter 3 — Graph values: `disGraphValue` [G.34], `disIntegrand` [G.35], `pdfGraphValue` [G.36]

Moved from `DISFact/Graphs/FeynmanRules.lean` (2026-12-03) so that their bodies can be written
through the structured expressions of `DISFact/Graphs/GraphExpr.lean` (B18, option S1). Their
statements (signatures) and approved docstrings are unchanged.
-/

namespace DISFact

/-- **[G.34] TODO-def. Regulated value of a DIS cut graph:** the contribution of `Γ` to
`F_i(x, Q²)` at `d = 4 − 2ε` (projector applied, traces taken, loop integrals done with `D`,
counterterm vertices valued by `ct`, including the current counterterm `ctCurrent` (decision of
the project lead, 2026-12-03, B16), renormalization scale `μ`; target-leg momenta integrated in
4 dimensions, not continued: decision of 2026-12-02), as the coefficient of
`(g_s/4π)^{gPower Γ} = a_s(μ)^{gPower Γ / 2}` (decision Q-D6, 2026-12-02), including the
labelling factor `1/(nV! · nH!)` (decision Q-D2, 2026-12-02). 

**Body** (decision of the project lead, 2026-12-03, B18 option S1): the dim-reg evaluation
[GE.17] of the graph's expression [GE.19]; the evaluation itself is the TODO-def [GE.15]. -/
noncomputable def disGraphValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  GE.evalD D (GE.disExpr th ct T Γ i x Q μ) ε

/-- **[G.35] TODO-def. Four-dimensional integrand of a DIS cut graph** (projected and traced),
UV-renormalized at integrand level, as used in the region analysis (H4, H5); it is integrated
against `cutMeasure Γ` ([G.31a]). For `gPower ≤ 2` (decision Q-D6, 2026-12-02)
the UV counterterms are integrand-level subtractions of the large-momentum asymptote (Collins
§9.5), with a finite compensator so that they reproduce MS-bar at one loop (decision of the
project lead, 2026-12-03, B12 option (iii); compensator form, option (iii′), decision of
2026-12-04; `NOTES/report-agent-M-B12.md` §2–§3, `NOTES/report-agent-M-phaseT-vertex.md`):
* each one-loop UV-divergent subgraph `γ` (the current vertex, the quark self-energy) is
  subtracted by its large-`l_T` asymptote at fixed `l⁺` along rays (covariant zero-momentum
  subtractions are pure zero modes in light-front variables): the degree-0 and odd terms, and the
  `|l_T|⁻²` term IR-regulated at the renormalization scale, `a_γ(l⁺, l̂_T)/(l_T² + μ²)`, with
  their full dependence on the direction `l̂_T` (so that the 4-dimensional remainder is absolutely
  integrable) ([G.35s.d9] `uvSubtractionRay`; at `r = 0` [G.35s.d8] `uvSubtraction`);
* the compensator: the finite term `−∂_ε ā_γ,ε(l⁺)|_{ε=0} · b(l_T²)` is added, where `ā_γ,ε` is
  the angular average (in `d − 2` transverse dimensions) of the `|l_T|⁻²` coefficient and
  `b = μ²/(π(l_T² + μ²)²)` is a normalized bump. Then the dim-reg value of the subtraction equals
  the MS-bar counterterm (`ctCurrent`, `ctQuark`, pinned by H1 finiteness) times the reduced
  graph up to `O(ε)`, entrywise ([G.35s.5]). A single tuned mass is not enough for real targets:
  the vertex coefficient is not `∝ γ^μ` at `O(ε)` (`NOTES/report-agent-M-phaseT-vertex.md`).
  **Choice** (project lead, 2026-12-03, Q-M3): the subtraction terms use `d`-dimensional Dirac
  algebra, like [G.34], so the subtraction term and the graph share one numerator, and
  `∂_ε ā_γ,ε` is taken in this convention;
* instantaneous terms are dropped, as in [G.34] (decision Q-G2);
* counterterm graphs (`ctQuark`, `ctCurrent`, …) have integrand `0`: their role is played by the
  subtractions inside the parent graph.
* **contour deformation: NOT done.** The decision B15 (b′) (project lead, 2026-12-03, marked
  REVISIT) plans it for the non-pinch zeros of the light-front energy denominators (ring zeros,
  present for target legs with `k² > 0`): deform the internal loop's transverse variable on the side
  fixed by the Feynman `i0`. The evaluator [GE.14] does not include this. It takes the limit
  `η → 0⁺` of the integrand on the real contour. The lemmas for the detour ([LF.25], [LF.26],
  `Foundations/Contour.lean`) are not used by any graph value. So ring zeros get no special
  treatment here, and a target for which they spoil integrability does not satisfy H5;
What [R.15] needs at `k ≤ 2` is weaker than equality with the dim-reg values. After the region
subtractions, the dim-reg values of the UV subtractions and counterterms, summed over graphs, tend as
`ε → 0` to a power-suppressed `L(Q)` ([R.15a.3], [R.15a.3.E]; hypotheses there). This limit is not `0`
in general: the `ε`-dependence of the photon projector times the UV pole leaves a finite rest (B95).
Beyond one loop the 4-dimensional
renormalized integrand is not available in this form (`NOTES/blockers.md` B1). Normalization as
for [G.34]: coefficient of `(g_s/4π)^{gPower Γ}`, labelling factor `1/(nV! · nH!)` (decisions
Q-D2 and Q-D6, 2026-12-02). 

**Body** (decision of the project lead, 2026-12-03, B18 option S1): the four-dimensional
evaluation [GE.16] of the graph's expression [GE.19]; the evaluation itself, steps 1–4 above, is
the TODO-def [GE.14].

**All-orders:** only one-loop UV subgraphs (vertex, quark self-energy) are subtracted; all orders
needs forest-structured subtractions (#49) or a renormalized dim-reg remainder (#48). -/
noncomputable def disIntegrand (th : QCDTheory) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) : Integrand Γ :=
  GE.eval (GE.disExpr th ct T Γ i x Q μ)

/-- **[G.36] TODO-def. Regulated value of a PDF cut graph** for parton `a` at momentum fraction
`ξ`, `d = 4 − 2ε`, with Wilson-line Feynman rules ([G.40]); target-leg momenta integrated in
4 dimensions, not continued (decision of 2026-12-02); coefficient of
`(g_s/4π)^{gPower Γ}`, with the labelling factor `1/(nV! · nH!)` (decisions Q-D2 and Q-D6,
2026-12-02). 

**Body** (decision of the project lead, 2026-12-03, B18 option S1): the dim-reg evaluation
[GE.17] of the PDF graph's expression [GE.20]; the evaluation itself is the TODO-def [GE.15]. -/
noncomputable def pdfGraphValue (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) (ε : ℂ) : ℂ :=
  GE.evalD D (GE.pdfExpr th ct T a Γ ξ μ) ε

/-- **[GE.E33r] The order-0 PDF of the PDF-counterterm branch is the sum of the [G.36] values
over the PDF cut graphs with `gPower = 0`** (B30 Q2, project lead 2026-12-05; full order-0 PDF,
2026-12-06), i.e. the body of the bare PDF [H2.d3] at `k = 0`. -/
theorem GE.treePdfD_eq_sum_pdfGraphValue {nf : ℕ} (D : DimReg) (k : GE.Kin nf) (b : Parton nf)
    (ε : ℂ) (ξ : ℝ) :
    GE.treePdfD D k b ε ξ = ∑ Γ ∈ pdfGraphs nf b 0,
      pdfGraphValue ⟨nf, k.charge, k.gaugeParam⟩ D k.ct k.T b Γ ξ k.μ ε := by
  unfold GE.treePdfD pdfGraphValue
  refine Finset.sum_congr rfl fun Γ _ => ?_
  unfold GE.pdfExpr
  split
  · split <;> simp [GE.evalD, GE.termEvalD_of_pdfCt_none, GE.Term.base]
  · simp

end DISFact
