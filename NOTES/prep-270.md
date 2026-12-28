# P4.h16 · Limit of the order-two region sum

[Issue #270](https://github.com/jxi24/DISFact/issues/270) · Based on main at 2f93f78, including #330 and #332. See the [finite-regulator ledger](prep-270-h15.md) for the graph classes.

## Inputs for the remaining P4 branch

In `DISFact/Assembly/OrderTwoMatchingLimit.lean`, the conclusion of
`tendsto_sum_regionTermValue_two_of_classes` is the k = 2 goal in
`tendsto_sum_regionTermValue`. Its last two arguments are eventual in Q.
For each sufficiently large Q, they require the following statements at fixed i, x and μr.

| Source | Required class identity | Indices |
|---|---|---|
| #264 | `FiniteEps.RegionXClass` | Every flavor and anti, m, s with anti = true or m = s |
| #265 | `FiniteEps.RegionWClass` | Every flavor, both flows, and each c in Option Bool |

A proof for all positive Q can be restricted using `eventually_gt_atTop (0 : ℝ)`.
The punctured neighbourhood of ε = 0 can depend on Q. No uniformity in Q is needed.
The quark off-diagonal X classes are already handled in P4.h15. Keep both scale arguments positive and independent.

Once the two class proofs are available, import this module in `Factorize.lean`.
After the existing split at k = 2, the closing application has the following form,
where `hX` and `hW` stand for the two proved families.

```lean
exact tendsto_sum_regionTermValue_two_of_classes hξ ren hren T hT hfin hk i x hμr hμf hX hW
```

## Limit calculation

1. Use P4.h5 for the entire Born term, including the gluon index. P4.h3 converts the regulated convolution to the labelled Born delta sum at each ε.
2. In the hard term, P4.h16.a identifies the bare quark and antiquark densities with their renormalized tree values pointwise at **every** ε. This also covers the plus subtraction point.
3. Apply `HardKernel.tendsto_conv_hardKernel_treePdf` separately to each flavor and orientation. P4.h14.g25 and g28 identify the resulting convolutions at μr/Q and μf/Q. The logarithm is log(Q²/μf²). The electric charge squared enters once.
4. P4.h16.b restores the gluon index via P4.g0 and R.14. This step uses the current tree PDF vanishing result. Revisit it if #288 changes the tree gluon channel. It does not require a zero gluon hard coefficient.
5. Add the two finite-sum limits and apply the structure-function weight once. Transfer the result to the graph sum by eventual equality from P4.h15.

## Import boundary and final checks

Both coefficient identification and the finite-regulator identity previously reached `Factorize` through `OrderTwoSum`. For the eventual reverse import, `OrderTwoSum` now imports the four dependencies of `Factorize` directly. This keeps the UV lemmas available to downstream modules. The change is import-only.

Check the production module against current main. After the class proofs are connected, run
`#print axioms DISFact.tendsto_sum_regionTermValue` and
`#print axioms DISFact.dis_factorization_oneLoop`. The conditional result alone cannot certify P5.1.
