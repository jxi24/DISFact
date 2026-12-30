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

[Issue #288](https://github.com/jxi24/DISFact/issues/288) tracks the implementation. The [operator design](gh:NOTES/design-gluon-pdf.md) uses a single endpoint on each side of the cut and an adjoint Wilson line. On the representative tree, the two propagator constraints and the Wilson line force all four gluon slots to carry one common color. Lean verifies that all six Lorentz terms contract for every assignment in the supported momentum split. The tree pre-integrand therefore reduces to 128 terms (eight colors and four spin indices on each target leg). Under the proposed D1 condition on the two target slots, the [spin sum](gh:DISFact/Graphs/GluonPdfSpin.lean) leaves the two transverse polarizations. On the measured plus-momentum slice the representative graph gives the Collins density divided by 3! × 6!. The [labelling calculation](gh:DISFact/Graphs/GluonPdfLabels.lean) sums over all 4,320 labellings of this tree, cancelling the denominator. The canonical Wilson routing fixes the measured momentum, and integrating the sum gives the Collins formula for 0 < ξ < 1 under D1 and the target scaling assumptions. The [adjoint Wilson factor](gh:DISFact/Graphs/GluonPdfWilson.lean) is invariant for any number of emissions. The full color proof covers graphs without three-gluon vertices. At a three-gluon vertex, the color sign and the Lorentz sign must be tracked together.

The [operator terms](gh:DISFact/Graphs/GluonPdfOperator.lean), [Lorentz contractions](gh:DISFact/Graphs/GluonPdfNet.lean) and [pre-integrand](gh:DISFact/Graphs/GluonPdfPre.lean) are separate from the evaluator used in the theorem. The [tree calculation](gh:DISFact/Graphs/GluonPdfTree.lean) studies the transverse density at interior momentum fractions. The [relabelling work](gh:DISFact/Graphs/GluonPdfRelabel.lean) addresses how the index sum transforms when half-edges are renamed. Lean also verifies that renaming half-edges and reordering metric links preserves the connected components of the Lorentz network.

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
