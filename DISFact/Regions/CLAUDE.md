# DISFact/Regions (blueprint chapter 5: regions, approximators, hypotheses H3–H5)

Look things up in `DISFact/Regions/INDEX.md`.

## Files
- `Region.lean` RG.1–RG.10: `Region`, `Region.A`, `CutGraph.IsRegion`, region order (`R ≤ R'` iff `A(R') ⊆ A(R)`, Q12).
- `Approximator.lean` RG.11–RG.15: `approx` [RG.11, TODO-def], `regionScale` [RG.12, TODO-def, one per region],
  `regionTerm`, `regionBefore`, `regionRemainder`.
- `Hypotheses.lean`: H4 `LeadingRegions.InclusiveDIS` and H5 `ApproximatorBounds` (one loop, `gPower ≤ 2`;
  H5 `integrable`, `hard`, accuracy weights). H3 itself is `TargetSubgraph.CollinearScaling` in `Graphs/FeynmanRules.lean`.
- `Examples.lean`: examples of DIS cut graphs and regions (non-vacuity). `SpacelikeWitness.lean`: spacelike
  witness target for the joint non-vacuity statement [P5.V].

## Conventions
- H3, H4, H5 are frozen hypotheses: never change a statement; stop and write a blocker if one looks wrong.
- Orders are counted in powers of `g_s` (`gPower`); H4/H5 are stated for one loop only (B6).
- `accuracyWeight` has a junk value at `λ* = 0` (B13): the nullness lemma is the planned fix, H5 is unchanged.
- Hypotheses are `structure`s passed as arguments; witnesses for non-vacuity live in `Examples` and `SpacelikeWitness`.

## NOTES that usually matter
Blockers B1, B6, B13, B15, B17, B19, B21 (H3/H5 interplay); questions Q10–Q14, Q-H3-*, Q-B19, Q-B15.
Design: `NOTES/design-hypotheses-roadmap.md`.
