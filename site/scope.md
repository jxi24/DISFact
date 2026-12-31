# Limits and open problems

## What the theorem does not say

- **It is not a derivation from QCD alone.** Power counting (H4, H5) and finiteness (H1) are hypotheses.
- **It is not an all-orders result.** The all-orders statement is written down, but not proved.
- **It is not shown to apply to a proton.** The hypotheses describe a class of target amplitudes.
- **It has no numerical error estimate.** The power \(p\) and the constants are not computed.
- **It is not uniform in \(x\).** Nothing is claimed about the limits \(x\to0\) and \(x\to1\).

## Open problems at one loop

### The gluon channel

The sum over partons formally includes the gluon, but each gluon term is zero in this version. The part of the code that evaluates graphs returns zero for the gluon operator and for photon–gluon fusion. This is a limit of the implementation and says nothing about gluons in hadrons.

For targets with a two-gluon amplitude, H5 can fail if the four-dimensional fusion remainder is nonzero while its regulated value vanishes.

#### What changes when gluons enter the sum?

At coupling power two there are two places to look. The hard correction for an incoming gluon multiplies the tree gluon PDF. The quark PDF also receives a contribution from gluon splitting. The proof has to account for both in the same factorization scheme.

[Issue #288](https://github.com/jxi24/DISFact/issues/288) tracks the implementation. The [operator design](gh:NOTES/design-gluon-pdf.md) uses a single endpoint on each side of the cut and an adjoint Wilson line. The [operator terms](gh:DISFact/Graphs/GluonPdfOperator.lean), [Lorentz contractions](gh:DISFact/Graphs/GluonPdfNet.lean) and [pre-integrand](gh:DISFact/Graphs/GluonPdfPre.lean) are staged separately from the active evaluator.

**Tree normalization.** The propagators and the Wilson line force all four gluon slots to carry one common color. All six Lorentz terms contract for every assignment in the supported momentum split. This leaves 128 terms, with eight colors and four spin indices on each of the two target legs. Under D1, the proposed restriction on the target amplitude, the [spin sum](gh:DISFact/Graphs/GluonPdfSpin.lean) leaves the two transverse polarizations.

Each labelling contributes the [transverse density](gh:DISFact/Graphs/GluonPdfTree.lean) divided by $3! \times 6!$. The [sum over the 4,320 labellings](gh:DISFact/Graphs/GluonPdfLabels.lean) cancels that denominator. With the canonical Wilson routing, integrating the sum on the measured momentum slice gives the Collins formula for $0 < \xi < 1$ under D1 and the target scaling assumptions.

**Beyond the tree.** The [Wilson color factor](gh:DISFact/Graphs/GluonPdfWilson.lean) is invariant under relabelling for any number of emissions. At a three-gluon vertex the color and Lorentz signs cancel for any transported linear test of that vertex. The [assignment sum](gh:DISFact/Graphs/GluonPdfRelabel.lean) can be reindexed once its factors are shown to agree. The [contraction proof](gh:DISFact/Graphs/GluonPdfContract.lean) tracks coefficients, shared Dirac indices and failed contractions. The [sum over choices](gh:DISFact/Graphs/GluonPdfChoices.lean) permits independent reordering of vertices, propagators and their alternatives, including repeated terms. This result assumes matching local terms and a fermion factor that respects the transported slots.

**Quark chains.** The [Dirac reduction](gh:DISFact/Graphs/GluonPdfDummy.lean) is independent of the names of shared Lorentz indices in both dimensional schemes. This includes crossed pairs and fresh indices introduced during reduction. The [fermion proof](gh:DISFact/Graphs/GluonPdfChains.lean) follows every open path and transports the matrix at a specified start on a closed cycle.

**Relabelling beyond the tree.** For bare gluon PDF graphs through order two in Feynman gauge, the Lorentz sum is invariant under arbitrary labellings when there are no three-gluon vertices. [Reversing a gluon propagator](gh:DISFact/Graphs/GluonPdfFlip.lean) preserves even the checks on terms with zero coefficient. [Closed quark walks](gh:DISFact/Graphs/GluonPdfCycles.lean) can only be single-vertex loops in this scope. A two-vertex loop would be a target-leg correction, excluded by the PDF graph conditions. With two target legs on opposite sides the result extends to the [spin and color sum](gh:DISFact/Graphs/GluonPdfRelabel.lean). For graphs without quark fields or quark–gluon vertices, [all six slot orders](gh:DISFact/Graphs/GluonPdfCubic.lean) give the same [Lorentz sum weighted by the three-gluon color factors](gh:DISFact/Graphs/GluonPdfBoson.lean) under relabelling in the supported bare split. This includes [zero color factors and repeated alternatives](gh:DISFact/Graphs/GluonPdfPaint.lean). The [mixed case](gh:DISFact/Graphs/GluonPdfMixed.lean) cannot occur here. The two vertices use the full coupling order. Wilson reachability then forces either the quark vertex or the connected pair to be a single-leg correction, excluded by Q-TLEG.

**Full bare pre-integrand.** [`gluonOpPre_relabel`](gh:DISFact/Graphs/GluonPdfRelabel.lean) proves that arbitrary vertex and half-edge permutations give the same optional result for a gluon PDF graph with two target legs on opposite sides, using the pulled-back momentum routing. This includes the [Wilson denominators](gh:DISFact/Graphs/GluonPdfSegments.lean), [loop sign and endpoint choices](gh:DISFact/Graphs/GluonPdfLookups.lean), and [remaining color factors](gh:DISFact/Graphs/GluonPdfColour.lean). Inputs outside the evaluator’s scope return `none` in both labellings.

[Target configurations](gh:DISFact/Graphs/GluonPdfTargets.lean) are now covered at every arity except for one ordering change. For three or more legs the signed exchange law handles identical slots, including multiple open quark chains. The [short-list proof](gh:DISFact/Graphs/GluonPdfShort.lean) isolates the exception to reversing a same-side quark and antiquark of the same flavor. Their two ordered amplitudes can be independent. The bare result for that reversal requires an extra equality.

The [B184 numerical check](gh:scripts/gluon_pdf_target_order.py) found four affected graphs. The support test excludes all four, but the bare evaluator runs before that test. [The ordering decision](gh:NOTES/blockers/B184.md) remains open. These results concern the staged gluon operator.

The joint switch still requires photon–gluon fusion, quark–gluon mixing in the PDF counterterms, and a matching proof that retains the gluon summand. The [numerical comparisons](gh:scripts/gluon_pdf_check_d.py) test individual graph classes before integration. They leave the regulated graph sums and their limits to be proved.

### Can all hypotheses hold together?

If no target satisfied H1 to H5, the theorem would be empty. H3 alone can be satisfied, and that is proved. That a nontrivial target satisfies all five is stated as `oneLoop_hypotheses_nonvacuous` and still open ([issue #271](https://github.com/jxi24/DISFact/issues/271)).

### Hypotheses that are stronger than necessary

- H5 excludes targets with a general spin structure. The [weaker version](result.md#three-versions-in-lean) of the theorem removes this at the price of one assumption on the remainder.
- H3 excludes a stable proton whose lowest-order density falls like \((1-\xi)^b\) with \(b\le2\) at large \(x\) ([note](gh:NOTES/h3-decay-study.md)). Typical fits have \(b\approx3\), but some NNPDF replicas fall more slowly.

### Smaller restrictions

| Topic | Now | Status |
|---|---|---|
| Gauge | Feynman gauge | other covariant gauges: [#57](https://github.com/jxi24/DISFact/issues/57) |
| Quark masses | zero | not covered |
| Structure functions | \(F_1\), \(F_2\), photon exchange, unpolarized target | no \(F_3\), no spin dependence |
| Color group | SU(3) | general SU(N) later |

## Where the live list is

The [status page](status.md) lists each unfinished Lean proof and each open blocker. It is updated automatically.
