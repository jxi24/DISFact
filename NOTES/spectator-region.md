# [HO2] Spectator quarks and the region boundary (#349)

Proposal for review after #270. B32(g) remains in force. No definition changes here.

## A power-four witness for finding B-1

In [the Lean check](../scripts/SpectatorRegion.lean), the active line runs
T–cL–a | b–cR–T and the other flavor runs T–x | y–T. Gluons join x to a and y to b.
The bar denotes the cut. In namespace `DISFact.SpectatorCheck`:

- `member` proves membership in `disGraphs 2 4`, including the target-leg exclusion.
  A spectator correction touching T has an exit towards the current on each included
  side, and an additional cut exit if it contains just one spectator vertex.
- `noRegion` rules out every A. Left target darts 0 and 2 are distinct quarks.
- `remaining` proves all eleven other [RG.5] clauses for A = {T,x,y}.
  Its attachments are {0,10} on the left and {1,13} on the right. Each side has
  one active quark-like line and one gluon. The additional target legs stay inside A.
  Taking A = {T} exposes both 0 and 2, violating `attach_one_quark` even after the edit.

These are graph facts. Interpreting the gluons as K gluons and establishing a
leading-power Wilson-line contribution still require the physics argument.

## Proposed old → new for the lead

[RG.5] `CutGraph.IsRegion` in `DISFact/Regions/Region.lean`. Old field:

```lean
  target_one_quark : ∀ s, ∀ h ∈ Γ.targetLegs s, ∀ h' ∈ Γ.targetLegs s,
    isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h'
```

New: delete this field. Keep `target_no_ghost`, `attach_one_quark`,
`attach_not_cut` and every other clause. Count quarks crossing from A into H.
Update [RG.D7] in `Regions/RegionDec.lean` in tandem, including its positional
constructor and equivalence proof. Recheck the witness against the new predicate.

## Migration inventory at 7a70def

The 14 named constructor or transport files under DISFact (omit .lean) are

- Regions/{Examples,TargetTop}
- Graphs/GraphExprExamples
- Assembly/{AssemblyBornClassify,CtHandbagRelabelRegion,HardKernelAntiRoute,
  OrderOneMatch,PartnerIdentityAnti,PartnerIdentityRegions,RouteClassRight,
  UVCancelVertexLeftChain,UVStruckCtGraph,UVStruckGraph,UVVertexSideSum}.

Remove the field proofs. TargetTop and AssemblyBornClassify also read the field.
Other readers are Assembly/{BubblePairs,CtKeep,OrderOneTargetOnly,OrderTwoClassify,
OrderTwoRegions}. Update the explanation in Assembly/OrderTwoSkeleton.
Audit with `rg -n target_one_quark DISFact -g '*.lean'` plus the positional check above.

First derive low-order target uniqueness from full IsDIS (including Q-TLEG),
power ≤ 2 and the remaining clauses, independently of classification results
that already use uniqueness. Then replace the projections in low-order proofs.
[RG.T8] `isRegion_target` uses IsDISBase and cannot generally recover uniqueness
from a region after this edit. Propose an explicit uniqueness premise there,
supplied by the new lemma at `exists_top_target`. Audit calls before changing
any statement. Keep a separate hypothesis for unrestricted powers.

## Low-order check

Run from the repository root. The second pass includes the missing flavor-1
left counterterm current.

```sh
python3 -I scripts/review/regions_k4.py | tail -1
sed "s/('ctcur',0)\\]:/('ctcur',0),('ctcur',1)]:/" scripts/review/regions_k4.py | python3 -I - | tail -1
```

| k ≤ 2 | pairings | IsDIS | with region | changed by deletion |
|---|---:|---:|---:|---:|
| original | 27,911 | 544 | 154 | 0 |
| both flavors | 27,922 | 548 | 156 | 0 |

Deletion can only add regions. The scan checks for sets failing solely on
this field. It covers the Python model with nf = 2 and one half-edge ordering
per signature. The arbitrary-flavor Lean lemma remains open.

## PDF counterterms without a top

Reconsider B32(c) in Assembly/FactorizeRemainder after lead approval.
Old [P4.d1.d7–8] `pdfCtMap` uses
`Finsupp.linearCombination ℂ (pdfCtTerm ren Γ R.A μr μf)` unconditionally.
Proposed new rule above power two: use that map exactly when
`∃ H : Region Γ, R ≤ H ∧ H.A = {t}`, with t the unique target, and the zero
linear map otherwise. Preserve the low-order implementation pending the
uniqueness proof. Apply the guard before [P4.d1.d9] recursion.

For this graph every map then vanishes. Induction over the region recursion
gives equal bare and renormalized terms, so their evaluated difference
`regionPdfCt` is zero. For graphs with a target-only top, still prove the
top cancellation [P4.d1.2] with the appropriate lower-order convolutions,
UV matching and power-four forests. This example supplies no such identity.
The lead should decide the region and counterterm changes together.
