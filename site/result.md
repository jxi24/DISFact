# The result

## The process

An electron scatters off an unpolarized hadron through the exchange of one photon with virtuality \(Q^2=-q^2\). Only the electron is observed. The hadronic part is described by two structure functions, \(F_1(x,Q)\) and \(F_2(x,Q)\). QCD has massless quarks, and the theorem is stated in Feynman gauge.

## The statement in words

Fix the scheme (\(\overline{\text{MS}}\)). There are coefficients \(C^{(j)}_{i,a}\) such that for **every** target \(T\) that satisfies the hypotheses, for each power \(k=0,1,2\) of the coupling, for \(F_1\) and \(F_2\), and for each \(0<x<1\) and \(\mu_r,\mu_f>0\), there are \(p>0\) and \(N\) with

\[
F_i^{[k]}(x,Q;\mu_r)=w_i(x)\sum_{j=0}^{\lfloor k/2\rfloor}\sum_a\Big[C^{(j)}_{i,a}\big(\tfrac{\mu_r}{Q},\tfrac{\mu_f}{Q}\big)\otimes f^{[k-2j]}_{a/T}(\mu_f;\mu_r)\Big](x)+O\!\Big(\big(\tfrac mQ\big)^{p}\ln^{N}\tfrac Qm\Big),\qquad Q\to\infty .
\]

The convolution is \([C\otimes f](x)=\int_x^1\frac{\mathrm d\xi}{\xi}\,C(x/\xi)\,f(\xi)\), with \(C\) a distribution: a delta function, a plus distribution and a regular part. The weights are \(w_1=1\) and \(w_2=x\).

## How to read it

**The order of the quantifiers is the physics.** The coefficients come first, the target second. So the same \(C\) serves a proton, a pion or a single quark. The power \(p\) and the constants in the error may depend on the target and on \(x\).

**The order \(k\) counts couplings outside the target.** Lean cannot describe a real proton. The target enters as a blob \(T\) with parton legs, as in Collins (8.67). The interactions inside it are not expanded. The index \(k\) counts powers of \(g_s\) in the graph outside the blob, so one gluon from the target attached to the hard line has \(k=1\).

| \(k\) | Right-hand side | Physics |
|---|---|---|
| 0 | \(C^{(0)}\otimes f^{[0]}\) | the parton model |
| 1 | \(C^{(0)}\otimes f^{[1]}\) | one gluon from the target becomes part of the Wilson line in the parton density |
| 2 | \(C^{(0)}\otimes f^{[2]}+C^{(1)}\otimes f^{[0]}\) | one loop: the collinear part goes into the density, the hard part into the coefficient |

**It is pointwise in \(x\).** The textbook statement holds after averaging over \(x\) (Collins (11.2)). Here the target amplitude is assumed to be smooth enough, in the sense of Hölder continuity, for a statement at each interior \(x\). It is not uniform as \(x\to0\) or \(x\to1\).

**The error is a power.** \(p\) is not computed. The theorem says that some positive power exists.

## Three versions in Lean

All are in [`DISFact/Main.lean`](gh:DISFact/Main.lean) except the second.

| Name | Scope | State |
|---|---|---|
| `dis_factorization_oneLoop` | \(k\le2\), Feynman gauge, H1 to H5 | proved |
| `dis_factorization_oneLoop_of_graphRemainder` ([file](gh:DISFact/Assembly/GraphRemainder.lean)) | the same, with H4 and H5 replaced by one weaker assumption per graph | proved |
| `dis_factorization_feynmanGauge`, `dis_factorization` | all orders | stated, not proved |

The weaker assumption of the second version is: for each uncut graph, the remainder after subtraction, summed over its cuts, tends to a power-suppressed function of \(Q\) as \(\epsilon\to0\).
