# What is assumed

A theorem is only as good as its hypotheses. DISFact uses no hidden axioms: each physics input is a named Lean structure that appears in the statement. There are five.

| | In one sentence | Kind of input |
|---|---|---|
| **H1** | The renormalized structure functions and parton densities are finite as \(\epsilon\to0\) | renormalizability, cancellation of infrared poles |
| **H2** | The counterterms are those of the \(\overline{\text{MS}}\) scheme | definition of the scheme |
| **H3** | The target amplitude is collinear: soft in virtuality and \(k_T\), with the right support | what a hadron is |
| **H4** | After subtraction the phase-space integral of each graph is power suppressed | power counting |
| **H5** | The approximators are accurate in the way that power counting needs | accuracy of the collinear approximation |

!!! warning "Power counting is assumed, not proved"
    The proof shows that the subtractions, Ward identities, matching and renormalization combine correctly **given** H4 and H5. It does not prove from QCD that no other momentum region matters.

## H1: finiteness

`MSbarScheme.FiniteFor`, [Renorm/Hypotheses.lean](gh:DISFact/Renorm/Hypotheses.lean). For the given target the sums over graphs that define \(F_i\) and \(f_a\) have a limit as \(\epsilon\to0\), through order \(k=2\). In addition the renormalized one-loop quark self-energy is finite at spacelike momentum. Physically this combines ultraviolet renormalizability with the cancellation of infrared poles between real and virtual cuts (Kinoshita, Lee and Nauenberg).

Dimensional regularization itself is not assumed. It is constructed, by continuing the transverse integrals in the dimension, and shown to satisfy Wilson's axioms.

## H2: the scheme

`MSbarScheme.Valid`, same file. The counterterms are pure poles in \(\epsilon\), with \(S_\epsilon=(4\pi)^\epsilon/\Gamma(1-\epsilon)\) for each loop. The parton densities are renormalized by a convolution. At one loop the quark kernel is

\[
Z^{(1)}_{qq}=-\frac{S_\epsilon}{\epsilon}\,P^{(0)}_{qq},
\]

and the counterterms of the current and of the quark field agree (\(\delta_1=\delta_2\)), as current conservation requires.

## H3: the target

`TargetSubgraph.CollinearScaling`, [Graphs/FeynmanRules.lean](gh:DISFact/Graphs/FeynmanRules.lean). The target is any amplitude \(T(k_1,\dots,k_n)\) with these properties:

- **Support.** The plus momentum that leaves the target on the left of the cut is a fraction \(0<\xi\le1\) of \(P^+\), and no single leg carries more than \(P^+\).
- **Momentum conservation** across the cut.
- **Decay.** At a fixed distance from \(\xi=1\) the amplitude falls faster than any power of \(|k^2|\) and \(k_T^2\) in units of \(m^2\). Up to \(\xi=1\) only one power, larger than \(3/2\) for each leg, is required. At small \(k^+\) it may grow like \(|k^+/P^+|^{\eta-1}\) with \(\eta>\tfrac12\), so parton densities may rise at small \(x\).
- **Smoothness.** It is Hölder continuous inside the support, and also where gluon legs reach zero plus momentum. There it has additional bounds, needed because the Wilson line has poles at that point.
- **Stable target.** The total momentum that leaves the target is not timelike.

The perturbative power-law tail at large \(k_T\) belongs to the explicit graphs, not to \(T\).

## H4 and H5: power counting and accuracy

`LeadingRegions.InclusiveDIS` and `ApproximatorBounds`, [Regions/Hypotheses.lean](gh:DISFact/Regions/Hypotheses.lean). For each graph there is a positive envelope \(E\) on phase space. With \(\lambda_\star\) the smallest scale among the non-maximal regions:

\[
|r(\Gamma)|\le C\min\!\Big[\Big(\frac{\lambda_\star}{Q}\Big)^{a},\Big(\frac{m}{\lambda_\star}\Big)^{b}\Big]E\quad\text{(H5)},\qquad
\int\min[\dots]\,E\;=\;O\Big(\Big(\frac mQ\Big)^p\ln^N\frac Qm\Big)\quad\text{(H4)}.
\]

The first factor says that the collinear approximation is good when the momentum is nearly collinear. The second says that what remains is small when the momentum is hard. Soft exchanges, final-state jets and Glauber momenta do not appear as separate regions: that they cancel or are suppressed in the inclusive cross section is part of these hypotheses and of H1.

H5 also asks that the regulated remainder converges to the four-dimensional one.

## Do real hadrons satisfy them?

This is not proved. What is known, on paper and by numerics:

- **H5 is too strong for a general target.** One of its integrals diverges if the small spin component of \(T\) does not vanish at \(k^-=0\). The weaker assumption of `dis_factorization_oneLoop_of_graphRemainder` avoids this. In a model calculation it holds for the vertex graph with such targets ([note](gh:NOTES/generic-targets.md)).
- **H3 allows realistic behaviour at large \(x\).** For a stable proton \(k^2\to-\infty\) as \(\xi\to1\). The decay clause was weakened there, so that a lowest-order density may fall like \((1-\xi)^b\) for each \(b>2\). Fitted valence densities have \(b\approx3\) ([note](gh:NOTES/h3-decay-study.md)).
- An explicit model target with quark density \(\propto(1-\xi)^2\) satisfies the assumptions of the version of the theorem that replaces H4 and H5 by a weaker condition on the summed cuts. This is proved (`oneLoop_graphRemainder_hypotheses_nonvacuous`, [notes](gh:NOTES/plan-nonvacuity.md)).
- The same with H4 and H5 themselves is stated in Lean (`oneLoop_hypotheses_nonvacuous`) and still open.
