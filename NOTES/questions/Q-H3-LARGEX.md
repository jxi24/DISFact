# Q-H3-LARGEX: the H3 clause `decay` at large x and at small `k⁺`

**Affects:** `CollinearScaling.decay` (`DISFact/Graphs/FeynmanRules.lean`), the same clause of `CollinearScalingBase` (`DISFact/Regions/Hypotheses.lean`).

**Decision (project lead, 2026-12-29): approved and implemented (#374).** First postponed until the one-loop proof was finished (#372); then the exact text was approved the same day:

```lean
decay : ∃ η N₀ : ℝ, 1 / 2 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ legs spins colors,
  (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
    (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
    (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks) ∧
  ∃ C : ℝ, ∀ ks, (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N₀ ks
```

The proofs read the clause only through `DISFact/Regions/DecayMargin.lean` and use `0 < η` only: `1/2 < η` is there for H4/H5 to be satisfiable (point 2).

1. **Large x** (#366, `NOTES/h3-decay-study.md` section 5). Decay faster than every power, uniformly up to `ξ = 1`, does not fit a stable proton whose PDF falls like `(1−x)³`.
   Proposal: every `N` with a constant that depends on the margin `1 − ξ ≥ δ`, plus one power `N₀ > 3/2` uniform up to `ξ = 1`. The new clause is weaker than the present one.
2. **Small `k⁺`** (#342, `NOTES/generic-targets.md`). With the exponent `η ≤ 1/2` the cat's-ears vertex graph is not power suppressed (numerics on a model, not proved).
   Proposal: `1/2 < η` in place of `0 < η`. It means that `∫ξ f⁰ dξ` converges at small `ξ`; fitted quark PDFs satisfy it.
