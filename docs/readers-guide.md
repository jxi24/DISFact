# Reading DISFact as a physicist

Start with [the one-loop statement](../DISFact/Main.lean) and read the quantifiers
from left to right. A single set of hard coefficients must work for **every**
target satisfying the hypotheses. The coefficients are chosen before the target.
The size and power of the error can depend on the target and on the fixed kinematics.

**Proof status.** The one-loop theorem is proved from hypotheses H1–H5, for k ≤ 2, in
Feynman gauge, for quark and antiquark channels. All-orders factorization is stated but open.
A successful build alone does not certify a result: `#print axioms` must list only
`propext`, `Classical.choice` and `Quot.sound`. That some nontrivial target satisfies all
hypotheses together (`oneLoop_hypotheses_nonvacuous`) is also still open. It is proved with
`GraphRemainderSuppressed` in place of H4 and H5 (`oneLoop_graphRemainder_hypotheses_nonvacuous`).

## 1. What is the prediction?

Read `dis_factorization_oneLoop` with massless quarks in Feynman gauge (ξ = 1).
Hold Bjorken x strictly between zero and one and both scales μᵣ and μ𝒻 positive
and fixed. For each k = 0, 1, 2 the claim as Q grows is

$$
F_i^{[k]}(x,Q;\mu_r) =
w_i(x)\sum_{j=0}^{\lfloor k/2\rfloor}\sum_a
\left[C_{i,a}^{(j)}(\mu_r/Q,\mu_f/Q)\otimes
 f_{a/T}^{[k-2j]}(\mu_f;\mu_r)\right](x)
+ O\!\left((m/Q)^p\log^N(Q/m)\right).
$$

Here p is positive, N is a natural number and m is the target scale.
`powerScale` names that error scale. There is no uniform endpoint estimate in x.
`StructFn` selects F₁ or F₂. `StructFn.weight` gives 1 or x respectively.
The coefficient in the second slot is for F₂/x. In the notation of Collins
(8.83b) this puts the factor 1/z into the partonic coefficient.

**Count couplings outside the target blob.** k counts powers of the strong
coupling gₛ there. j counts powers of the hard expansion parameter aₛ.
Thus a graph with a single target gluon can contribute at k = 1.
Suppressing the flavor sum and the overall weight gives a useful check.

| k | Contributions to match | Interpretation |
|---|---|---|
| 0 | C⁽⁰⁾ ⊗ f⁽⁰⁾ | Handbag |
| 1 | C⁽⁰⁾ ⊗ f⁽¹⁾ | Target gluon and the Wilson line |
| 2 | C⁽⁰⁾ ⊗ f⁽²⁾ + C⁽¹⁾ ⊗ f⁽⁰⁾ | Separate the hard correction from the PDF correction |

**Only quark and antiquark channels contribute in this version.**
[Parton labels](../DISFact/Graphs/Graph.lean) include a gluon in `Parton`.
The tree gluon coefficient vanishes. The other possible term at k = 2
multiplies a tree gluon PDF that the evaluator sets to zero. The regulated
photon–gluon fusion value is also zero in this implementation. No conclusion
about the gluon content of a physical hadron follows.

## 2. What must the reader accept?

Read these as conditions on the theorem. In particular, **power counting is assumed**.
H3 alone does not establish H4 or H5 for a proton.

| Input | Where to read | What to check |
|---|---|---|
| H1 | [Renormalization hypotheses](../DISFact/Renorm/Hypotheses.lean), `MSbarScheme.FiniteFor` | The DIS and PDF sums for this target have finite limits through k = 2. Separately, the one-loop off-shell quark self-energy has a finite limit for every flavor at spacelike momentum. |
| H2 | Same file, `MSbarScheme.Valid` | Local MS-bar counterterms, PDF renormalization by convolution, the specified one-loop quark kernel and the current/field counterterm identity δ₁ = δ₂ near ε = 0. |
| H3 | [Target data](../DISFact/Graphs/FeynmanRules.lean), `TargetSubgraph` and `TargetSubgraph.CollinearScaling` | Support, momentum conservation, spacelike total momentum, decay and small-plus bounds, interior Hölder control and continuity conditions as gluon plus momenta vanish. |
| H4 | [Region hypotheses](../DISFact/Regions/Hypotheses.lean), `LeadingRegions.InclusiveDIS` | For each forward graph an envelope E has a power-suppressed integral when multiplied by the accuracy weight. |
| H5 | Same file, `ApproximatorBounds` | The cut sum satisfies the integrability and approximation estimates needed to bound the remainder. Its regulated version also obeys the continuity condition below. |

H4 supplies the **integrated** estimate. H5 explains why it applies to the
**subtracted** expression. In the collinear regime the bound improves as
λ★/Q decreases. In the hard regime it improves as m/λ★ decreases.
`accuracyWeight` takes the smaller of the two powers. λ★ is the smallest
radial scale among non-maximal regions, with Q as the fallback.

`ApproximatorBounds.dimReg` asks for a radial representation of each
cut-summed remainder at sufficiently large Q. Almost-everywhere convergence,
regularity at transverse dimension two and an integrable majorant uniform
in small nonzero ε allow the limit through the outer integral.

Three restrictions matter when testing a model. They come from paper arguments and
numerics outside the formal proof.

- **Spin structure.** H5 integrability fails at k = 2 if the γ⁻ component stays nonzero at
  k⁻ = 0 ([B103](../NOTES/blockers/B103.md), [B105](../NOTES/blockers/B105.md)). The theorem
  `dis_factorization_oneLoop_of_graphRemainder` ([file](../DISFact/Assembly/GraphRemainder.lean))
  replaces H4 and H5 by one weaker assumption on each graph. In a [model study](../NOTES/generic-targets.md)
  the vertex graph satisfies it for such targets.
- **Gluon pairs.** For a gluon-pair amplitude the four-dimensional fusion remainder can be
  nonzero. It cannot match the evaluator's zero regulated value ([B135](../NOTES/blockers/B135.md)).
- **Large x.** For a stable proton k² → −∞ as ξ → 1. H3 asks for decay faster than every
  power only at a margin from ξ = 1, and for one power N₀ > 3/2 per leg up to ξ = 1. This allows a tree
  PDF that falls like (1 − ξ)^b with b > 2 ([study](../NOTES/h3-decay-study.md)). [Fitted
  valence PDFs](../NOTES/pdf-sets.md) typically have b near 3.

## 3. What is calculated?

1. Start with a [cut graph](../DISFact/Graphs/CutGraph.lean), `CutGraph`.
   The target supplies an amplitude. `disGraphs` and `pdfGraphs` select
   the graphs at the requested coupling power.
2. Follow `disIntegrand` to the four-dimensional integrand and
   `disGraphValue` and `pdfGraphValue` to regulated graph values.
   `radialDimReg` continues transverse integrations while the target legs
   remain four-dimensional. `F` and `pdf` use limits of the relevant sums.
   H1 supplies existence of these limits.
3. Read [the hard coefficient](../DISFact/Assembly/Coefficient.lean).
   At each order `coeff` chooses a regular distribution reproducing the
   limiting partonic pairing after subtracting lower hard orders convolved
   with partonic PDFs. The definition falls back to zero if no suitable
   limit exists. Establishing that the intended limit exists matters.
4. Inspect [the convolution](../DISFact/Renorm/MSbar.lean).
   `CoeffFn` stores a delta coefficient, a plus kernel and a regular kernel.
   `conv` pairs them against f(x/z)/z. For a plus kernel g, the subtraction
   on [x,1] also leaves the term −f(x) times the integral of g from 0 to x.
   Dropping that term would change the prediction even at interior x.

## 4. Follow one graph through the proof

**Identify the regions.** A [region](../DISFact/Regions/Region.lean)
satisfying `CutGraph.IsRegion` assigns a vertex set A to the target-collinear
part and its complement to the hard part. The order R ≤ S means A(S) ⊆ A(R).
A larger collinear set is subtracted earlier.

**Subtract overlaps.** The [approximator](../DISFact/Regions/Approximator.lean)
`approx` acts on symbolic terms. The [recursion](../DISFact/Subtraction/Identity.lean)
defined by `Subtraction.subtractionTerm` and `Subtraction.remainder` implements Collins
(10.4) and (10.5),

$$
C_R\Gamma=T_R\left(\Gamma-\sum_{S<R}C_S\Gamma\right),\qquad
r(\Gamma)=\Gamma-\sum_R C_R\Gamma.
$$

For two comparable regions S < R with S minimal, first form T_S Γ.
Then apply T_R to Γ − T_S Γ. The second term removes the overlap.
The recursion also works when the regions form a partial order.

**Bound the error.** [P3](../DISFact/Subtraction/Remainder.lean),
`remainder_bound`, applies H4 and H5 after summing cuts of each forward
graph, then sums the integrated bounds. This order allows cancellations
between cuts before taking an absolute value.

**Compare UV prescriptions.** [R.15](../DISFact/Assembly/Factorize.lean),
`F_eq_remainder_add_regionTerms`, relates the regulated calculation of F
to the four-dimensional remainder. A finite contribution survives pole
cancellation because the photon projector depends on ε. Track both the
power-suppressed function L(Q) and the separate regulated UV terms for
graphs outside `Keep` when reading this limit. The latter sum has its own
power-suppressed limit, so both errors enter the final bound.

**Match and assemble.** In that same file `tendsto_sum_regionTermValue`
matches the sum of regulated regions to the convolution. At k = 1 the
[Ward step](../DISFact/Assembly/OrderOneWardMatch.lean) turns a hard-line
gluon attachment into a Wilson-line attachment. At k = 2 the two contributions
in the table above must be recovered together. The final combination
`oneLoop_bound_of_R15_P4_P3` compares limits and collects the suppressed errors.

## 5. Independent checks

With a built checkout, import DISFact and open the DISFact namespace.
Use Lean's `#check` to inspect a statement and `#print axioms` to check its
dependencies. Start with these four tests, then inspect the main theorem.

| Declaration | Question |
|---|---|
| `radialDimReg_wilsonAxioms` | Does the concrete regulator obey the Wilson axioms? |
| `BornCheck.born_check` | Does the Born calculation reproduce the expected normalization? |
| `GE.pdfTreeLabellings_value` | What does the sum over tree PDF labellings evaluate to? |
| `HardKernel.isCoeffLimit_coeff_one` | Does the chosen one-loop quark coefficient realize the limiting pairing under its hypotheses? |

The one-loop quark coefficients also agree with the [published results](../NOTES/coefficient-literature.md).

## 6. Comparison with Collins

Equation numbers refer to J. C. Collins, *Foundations of Perturbative QCD* (2011).

| Topic | How to interpret the formalization |
|---|---|
| Local averaging, (11.2) | The conclusion is pointwise in interior x. H3 places explicit smoothness requirements on the target. |
| Soft exchanges, final-state jets and Glauber momenta | Only target-collinear and hard subgraphs are represented as regions. The necessary cancellation or suppression is left inside H1, H4 and H5. No separate contour deformation is proved. |
| Gluon polarization, (11.5) | The K part of the K + G split is the longitudinal contribution to follow into the Wilson line. The one-gluon proof establishes a specific Ward step. |
| Hard kinematics | The cut hard state fixes the projected plus momentum. The tail with k⁻ ≤ −q⁻ stays in the remainder. |
| Power estimates | A single minimum of two powers controls the error after subtraction. |
| UV treatment | Integrand subtraction and a compensator require the extra comparison in R.15. Dimensional continuation is transverse. |

### Symbol lookup

| Lean | Physics |
|---|---|
| `TargetSubgraph.amp` | Target blob B in (8.67), with full external-leg propagators |
| `approx` | T_R |
| `regionTerm`, `regionTermValue` | C_R Γ in four dimensions and its regulated counterpart with PDF renormalization |
| `regionRemainder` | r(Γ) in (10.5) |
| `MSbarScheme.Z` | PDF renormalization kernel, §8.3 |
| `pdf` | Order-k term of fₐ/T |
| `coeff` | Hard coefficient C⁽ʲ⁾, with the F₂ convention above |
| `msbarFactor` | Sε in (3.18) |
| `Keep` | At most one quark-like target leg per side of the cut |
| `remainderUVValueD` | Regulated UV correction in the comparison of prescriptions |
| `GE.Term.hardPlus`, `onShellHard` | Loop index for the projected plus component and the massless hard projection |
