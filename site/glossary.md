# Glossary

## Physics to Lean

| Physics | Lean | File |
|---|---|---|
| Structure functions \(F_1,F_2\) | `StructFn`, `F` | [Assembly](gh:DISFact/Assembly) |
| Weight \(1\) or \(x\) | `StructFn.weight` | |
| Target amplitude (blob) | `TargetSubgraph.amp` | [Graphs/FeynmanRules.lean](gh:DISFact/Graphs/FeynmanRules.lean) |
| Cut graph | `CutGraph` | [Graphs/CutGraph.lean](gh:DISFact/Graphs/CutGraph.lean) |
| All DIS or density graphs at one order | `disGraphs`, `pdfGraphs` | |
| Region \(R=(A,H)\) | `CutGraph.IsRegion` | [Regions/Region.lean](gh:DISFact/Regions/Region.lean) |
| Collinear approximator \(T_R\) | `approx` | [Regions/Approximator.lean](gh:DISFact/Regions/Approximator.lean) |
| Subtracted region term \(C_R\Gamma\) | `Subtraction.subtractionTerm` | [Subtraction/Identity.lean](gh:DISFact/Subtraction/Identity.lean) |
| Remainder \(r(\Gamma)\) | `Subtraction.remainder` | |
| \((m/Q)^p\ln^N(Q/m)\) | `powerScale` | |
| Dimensional regularization | `radialDimReg` | [DimReg](gh:DISFact/DimReg) |
| \(S_\epsilon\) | `msbarFactor` | |
| Renormalization kernel \(Z\) of the densities | `MSbarScheme.Z` | [Renorm/Hypotheses.lean](gh:DISFact/Renorm/Hypotheses.lean) |
| Parton density \(f_{a/T}\), order \(k\) | `pdf` | [Renorm/MSbar.lean](gh:DISFact/Renorm/MSbar.lean) |
| Coefficient \(C^{(j)}_{i,a}\) | `coeff` | [Assembly/Coefficient.lean](gh:DISFact/Assembly/Coefficient.lean) |
| Distribution: delta, plus and regular part | `CoeffFn` | |
| Convolution \(C\otimes f\) | `conv` | [Renorm/MSbar.lean](gh:DISFact/Renorm/MSbar.lean) |

## Labels used in the repository

Each Lean declaration starts with a label in brackets, taken from the [blueprint](gh:docs/blueprint.md).

| Label | Topic |
|---|---|
| H1 to H5 | the hypotheses |
| P0 | dimensional regularization |
| P1, W | Ward identities |
| P2 | the subtraction recursion |
| P3 | the bound on the remainder |
| P4 | regions to \(C\otimes f\), including the one-loop coefficients |
| P5 | the main theorems |
| R.15 | comparison of the ultraviolet treatments |
| B*n* | a numbered problem in the proof plan, in [NOTES/blockers](gh:NOTES/blockers/INDEX.md) |

## Terms

**Bjorken \(x\).** \(x=Q^2/(2P\cdot q)\).

**Cat's-ears graph.** A graph in which the two photons attach to different quark lines from the target.

**Collinear momentum.** \(k^+\sim Q\), \(k_T\sim m\), \(k^-\sim m^2/Q\): moving with the target.

**Cut.** The line through a graph that separates the amplitude from its complex conjugate. The lines it crosses are the final state.

**Hard momentum.** All components of order \(Q\).

**Hölder continuous.** \(|f(x)-f(y)|\le C|x-y|^\alpha\) for some \(\alpha>0\): between continuous and differentiable.

**K gluon.** The part of a collinear gluon whose polarization is along its momentum. It becomes part of the Wilson line.

**Leading twist, leading power.** Terms that are not suppressed by powers of \(m/Q\).

**\(\overline{\text{MS}}\).** Subtraction of poles in \(\epsilon\) together with the factor \(S_\epsilon\).

**Mathlib.** The mathematical library of Lean.

**`sorry`.** A placeholder for a missing proof in Lean. A theorem that depends on one is not proved.

**Universality.** The same coefficients hold for every target, and the same parton densities for every process.

**Wilson line.** The path-ordered exponential of the gluon field along a light-like line, which makes the operator in the parton density gauge invariant.
