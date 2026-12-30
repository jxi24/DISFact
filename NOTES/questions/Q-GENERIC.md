# Q-GENERIC: extra conditions on the target for deriving H1 and power suppression (#387)

**Decision (project lead, 2026-12-30): approved.** The theorem for a class of targets assumes, besides H3, two conditions on the forward amplitude with one quark or
antiquark pair. They are a separate assumption of the new theorem. **H3 is unchanged**, and so are the present main theorems.

1. **Expansion in `k⁻`** (`TargetSubgraph.MinusExpandable` [P5.G.d4]): one-sided power expansions of every order from the right, at every `k⁻`, for `0 < k⁺ < P⁺`.
2. **Regular edge** (`TargetSubgraph.EdgeRegular` [P5.G.d5]): the amplitude is 0 at `k⁺ = P⁺`, and its Hölder constant in `k⁻` grows at most like a power of `1/(1−ξ)`.

Lean text: `DISFact/Regions/RegularTarget.lean`. Reasons and the alternatives S1, S3, S4: `NOTES/generic-class-plan.md`, B2 and B3; counterexample without condition 2: `NOTES/generic-class-graphs.md`, section 5.

**Also approved (2026-12-30):** three test runs before the full proof: (a) a bound of the vertex real cut without the quadratic zero of the density, (b) the ladder with a transverse
spin component, (c) a paper list of the four-quark and quark–gluon graphs.

**Also approved (2026-12-30, after the test runs):** the full proof for quark and antiquark pairs only, starting with the falloff in `Q` of the vertex graph; a report after the first 3–5 runs,
before the rest (29–42 runs estimated in total).

**Not decided:** the optional clause `MinusNonpos`, and four-quark and quark–gluon amplitudes. That the example target and a
spectator model satisfy the two conditions is a paper argument so far.
