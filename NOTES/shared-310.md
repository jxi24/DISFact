# SF02 · Incoming beam incidence · #310

`DISFact/Graphs/BeamIncidence.lean` adds an external finite assignment. The family carries one `TargetSubgraph` and a direction label per beam. Its vertex function is injective and its image is exactly the designated target sites. The vertex predicate can be instantiated by `fun v => Γ.g.kind v = .target`. It never examines a cut side. Direction labels may coincide. An application needing distinct directions must state that separately.

| Obligation | Result in `DISFact.BeamIncidence` |
|---|---|
| DIS and PDF singleton | `singleton` uses the approved `CutGraph.targetVertex` witness. `singleton_dis` recovers the target, direction and half-edge set. `singleton_pdf` recovers the target and vertex. |
| Arbitrary renaming | `reindex` takes a bijection from new to old labels. Its coverage proof transports every site in both directions. `reindex_incidence` gives the transported incidence, target and direction. |
| Two independent incoming labels | `twoSites` accepts arbitrary T and U with their own masses, plus momenta and amplitudes. `twoSites_exchange` swaps both targets, directions and sites. |
| Exchange twice | `exchange_twice` proves equality of the full assignment for every transposition. |
| Ambiguous assignment | `no_alias` rules out equal vertices for the two distinct labels in every such assignment. |

For #312, reindex an external injection using the same bijection as the assignment. Conservation still needs an independent proof. For #318, use the recovered target to call the existing PDF definition.

The two-site fixture models only the target sites. No two-hadron cut graph, momentum convention or orientation prescription is introduced. Keep the original DIS and PDF graph predicates, the Q-TLEG exclusions and the graph-size argument unchanged. A future two-hadron graph needs a decision on lines between different targets, since the current `no_target_selfloop` excludes every target-to-target line.
