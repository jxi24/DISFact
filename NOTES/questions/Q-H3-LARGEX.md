# Q-H3-LARGEX: the H3 clause `decay` at large x and at small `k⁺`

**Affects:** `CollinearScaling.decay` (`DISFact/Graphs/FeynmanRules.lean`), the same clause of `CollinearScalingBase` (`DISFact/Regions/Hypotheses.lean`).

**Decision (project lead, 2026-12-29): postponed.** H3 stays as it is until the one-loop proof is finished and PR #306 is merged. Then both points below go into one change of `decay`.
The exact text needs the project lead's approval at that time; nothing here is frozen.

1. **Large x** (#366, `NOTES/h3-decay-study.md` section 5). Decay faster than every power, uniformly up to `ξ = 1`, does not fit a stable proton whose PDF falls like `(1−x)³`.
   Proposal: every `N` with a constant that depends on the margin `1 − ξ ≥ δ`, plus one power `N₀ > 3/2` uniform up to `ξ = 1`. The new clause is weaker than the present one.
2. **Small `k⁺`** (#342, `NOTES/generic-targets.md`). With the exponent `η ≤ 1/2` the cat's-ears vertex graph is not power suppressed (numerics on a model, not proved).
   Proposal: `1/2 < η` in place of `0 < η`. It means that `∫ξ f⁰ dξ` converges at small `ξ`; fitted quark PDFs satisfy it.

Until then the large-x region is a documented limit of the scope: the target cannot be a stable proton whose tree PDF equals a fitted PDF near `x = 1`.
