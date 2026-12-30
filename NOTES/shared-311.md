# SF03 · Cut incidence and measured graph sums

[Issue #311](https://github.com/jxi24/DISFact/issues/311) · DISFact/Graphs/CutMeasurement.lean

The observation predicate excludes the target independently of its side. The two endpoints and their sides suffice for incidence. `crosses_map` transports this predicate along a vertex map preserving both tests. The half-edge version uses the existing endpoints of a paired propagator.

* `crossing_iff` recovers G.18. The DIS cut test `dis_cut_not_wilson` uses the allowed species, while `pdf_wilson_crossing` extracts a crossing from G.21 Wilson path coverage whenever an eikonal slot is supplied.
* `selected_iff` checks the DIS current pair, graph constraints and Q-TLEG in both directions. `filter_dis` takes any finite sample containing all labelled DIS graphs at the requested power. It proves exact equality after selection. The supplied coverage obligation matters for a future catalogue.
* `measured_dis` keeps arbitrary complex amplitudes and weights on the original labelled graphs. The amplitude retains any symmetry factor. No quotient by graph isomorphism is taken.
* `measured_relabel` requires a bijection preserving membership, amplitude and weight on the sample. The amplitude premise still belongs to #97. The distinguishing-weight test changes a pair of cancelling contributions from zero to −1.

This extraction changes no approved predicate. It does not establish unitarity or a contour deformation. SF08 must identify which physical measurements and regulated sums satisfy the cancellation premises.
