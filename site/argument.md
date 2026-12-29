# The argument

<figure markdown="0">{{fig:logic}}<figcaption>Three results are proved from the hypotheses and then combined. H1 also enters the matching step.</figcaption></figure>

## 1. Sum the cut graphs

The structure function is a sum over cut Feynman graphs. Each graph contains two photon vertices, one target blob, and QCD lines and vertices in between. At a given order there are finitely many, and Lean enumerates them. The parton density is a second sum over cut graphs, with the light-cone operator and its Wilson line in place of the photons.

## 2. Find the regions

A graph contributes at leading power when part of it is collinear to the target and the rest is hard. A **region** is such a division \(R=(A,H)\): the target and the collinear lines in \(A\), both photon vertices in \(H\). The two parts are joined by one quark line on each side of the cut and any number of longitudinal gluons.

One graph can have several regions. The one-loop vertex correction has two.

<figure markdown="0">{{fig:vertex-regions}}<figcaption>The same graph, two regions. On the left the gluon is hard and belongs to the coefficient. On the right it is collinear and belongs to the parton density. The two regions overlap, so adding them would count the overlap twice.</figcaption></figure>

## 3. Subtract, starting with the smallest region

In each region the graph \(\Gamma\) is replaced by its collinear approximation \(T_R\Gamma\): only the plus momentum enters the hard part, and only the leading spin component is kept. To avoid double counting, smaller regions are subtracted first (Collins (10.3) to (10.5)):

\[
C_R\Gamma=T_R\Big(\Gamma-\sum_{R'<R}C_{R'}\Gamma\Big),\qquad
r(\Gamma)=\Gamma-\sum_R C_R\Gamma .
\]

So \(\Gamma=\sum_R C_R\Gamma+r(\Gamma)\) holds exactly. The first term will become \(C\otimes f\). The second must be small.

In Lean: `Subtraction.subtractionTerm` and `Subtraction.remainder`, in [Subtraction/Identity.lean](gh:DISFact/Subtraction/Identity.lean).

## 4. The remainder is small

This is where H4 and H5 enter. The remainder is bounded by the envelope times the smaller of two factors, and the integral of that is power suppressed. The bound is taken after summing over the cuts of a graph, because singularities in the final state cancel only in that sum.

In Lean: `remainder_bound`, in [Subtraction/Remainder.lean](gh:DISFact/Subtraction/Remainder.lean).

## 5. Compare two treatments of the ultraviolet divergences

The structure function is defined in \(4-2\epsilon\) dimensions with \(\overline{\text{MS}}\) counterterms. The remainder is bounded in four dimensions, with the divergence of each loop subtracted under the integral. The proof must show that both agree. The poles cancel in the sum over graphs. A finite rest survives, because the projections onto \(F_1\) and \(F_2\) depend on \(\epsilon\) and multiply \(1/\epsilon\) poles. This rest is shown to be power suppressed.

This step has no counterpart in the textbook. It is a large part of the formal proof. In Lean: `F_eq_remainder_add_regionTerms`, in [Assembly/Factorize.lean](gh:DISFact/Assembly/Factorize.lean).

## 6. Longitudinal gluons become the Wilson line

A gluon from the target with polarization along its momentum can attach anywhere on the hard line. In the sum over attachments a Ward identity cancels everything except a gluon attached to a straight light-like line. That line is the Wilson line in the operator definition of the parton density.

<figure markdown="0">{{fig:wilson}}<figcaption>One gluon, order k = 1. The same mechanism is needed for one gluon inside a one-loop graph and for two gluons, both at k = 2.</figcaption></figure>

With two gluons from the target, the two eikonal poles \(1/(l_1^++l_2^+-i0)\) and \(1/(l_2^+-i0)\) can come together. The bounds of H3 at zero gluon plus momentum control this limit.

## 7. Match

After steps 3 to 6 the sum over regions has the form of a hard factor times a parton-density graph. The coefficient \(C^{(1)}\) is defined from massless quark targets, by subtracting \(C^{(0)}\otimes f^{(1)}\) from the partonic structure function. Its limit as \(\epsilon\to0\) is computed explicitly ([formulas](coefficients.md)). The remaining terms at order \(k=2\) combine to \(C^{(0)}\otimes f^{[2]}+C^{(1)}\otimes f^{[0]}\).

In Lean: `tendsto_sum_regionTermValue`, in [Assembly/Factorize.lean](gh:DISFact/Assembly/Factorize.lean).

## 8. Combine

Both sides are limits of the same regulated sum. Uniqueness of limits gives the factorization formula, with the errors of steps 4 and 5. In Lean: `oneLoop_bound_of_R15_P4_P3`, and then `dis_factorization_oneLoop`.
