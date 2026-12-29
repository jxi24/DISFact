# P5.V with a forward-graph bound · #343

Study against main bb2de2e. Proposed for lead review. The goal is a nontrivial example for the weaker theorem. Existence under the current H4 and H5 stays open. See [B135](blockers/B135.md), the [original estimates](study-witness-dimreg.md#6-lemmas-left-for-the-witness-route) and [MatchingSplit](../DISFact/Assembly/MatchingSplit.lean).

## Statement for approval

In [Main.lean](../DISFact/Main.lean), keep the existing P5.V while considering an additional statement. Old → new for its hypothesis block is
`(∃ hLR : LeadingRegions.InclusiveDIS ren T, Nonempty (ApproximatorBounds ren T hLR))` → `GraphRemainderSuppressed ren T 2`.
The following candidate also **assumes approval** of B135 item 1. If the lead chooses a different charge condition the Born step must be revisited.

```lean
theorem oneLoop_graph_hypotheses_nonvacuous (th : QCDTheory) (hξ : th.gaugeParam = 1)
    (f : Fin th.nf) (hf : th.charge f ≠ 0) :
    ∃ ren : MSbarScheme th radialDimReg, ren.Valid ∧
    ∃ T : TargetSubgraph th.nf, T.CollinearScaling ∧
      ren.FiniteFor T 2 ∧ GraphRemainderSuppressed ren T 2 ∧
      (∃ k, T.treeQuarkDensity f k ≠ 0) ∧
      ∃ (i : StructFn) (x Q μr : ℝ), 0 < x ∧ x < 1 ∧ 0 < Q ∧ 0 < μr ∧
        F ren T 0 i x Q μr ≠ 0
```

This is a paper statement. B135 item 2 still needs the lead's choice of endpoint witness. A null-set argument alone does not settle a PDF pinned at ξ = 1. Recheck H3 and the pinned cut values for the chosen repair. Keep the strict positivity of both scales in H1. Select one scheme for all graphs, scales and partons. Check the gluon entry against the actual evaluator before committing to P.

## Two checks before starting the graph families

* **Scheme.** In this revision MSbarScheme.oneLoop_valid requires hP as well as hc. For non-gluon entries use the negative P0qq on the diagonal and zero off it. Keep the gluon row and column as explicit obligations of PDF finiteness. Match the quark counterterm to SE.quarkSelfEnergy_finite and use the same coefficient for the current.
* **Born.** Take x = 1/2 and μr = 1. The existing tree density at (1/2,−1,0) is 6 exp(−2). A nonzero point by itself does not prove a nonzero integral. Show positivity on an interior neighbourhood, fixed sign on the slice and vanishing of the other flavour and antiquark terms. Check that the repaired target preserves those facts. Apply BornCheck.born_check at a fixed ε ≠ 1 and prove regulator independence near zero at order zero to identify the limit defining F. Then the nonzero large-Q limit gives an admissible finite Q.

## What has to be estimated

For each forward graph G, group **only its cuts** at common ε. Use the sum of `remainderValueDExt` [R.15a.d2], including the subtraction of `remainderUVValueD`. Show that after continuation this sum has a finite complex punctured limit L_G(Q) for all sufficiently large Q and bound L_G by a positive power of m/Q times a finite log power. Constants, threshold and exponents may depend on G, i, x and μr. Define L arbitrarily below threshold. Cancellation between different G cannot establish this claim.

A useful sufficient lemma writes the cut sum as a finite Laurent principal part plus an integral of a regular kernel and a finite local term. Prove the principal part cancels at fixed G, justify continuation and the limit under an integrable majorant at fixed large Q, and bound the **combined** integral and local term at ε = 0. A direct closed form works too. This avoids constructing the V2 envelope, separate weighted absolute bounds on collinear and maximal terms, and identification with a four-dimensional remainder. It still requires the regulated UV terms, endpoint estimates and a proof for complex ε. The struck formula in study C §5 is a test case for signs and support, not an evaluator lemma.

H1 has a second, independent quantifier. `dis_finite` requires **every** Q > 0. Prove its cut-sum identities for the exact DIS terms at finite Q, including small-Q support changes. Do not assume H1 to invoke a UV cancellation lemma while proving H1. Extract the version using only `se_finite` where needed. [GraphRemainder.lean](../DISFact/Assembly/GraphRemainder.lean) now supplies the UV comparison and graph-to-sum bridge [P5.S.h12] in #360. Its hypotheses include H1. Once the witness is built, apply dis_factorization_oneLoop_of_graphRemainder [P5.S.5] directly. The bridge adds no work to this estimate and cannot discharge H1 itself.

## Work packages and dependencies

One run means roughly 60 tool calls. Estimates include adaptation to the chosen target. The ranges are planning judgments, not measured times.

| ID | Deliverable and status | Requires | Runs |
|---|---|---|---:|
| W | Repair the endpoint and transport H3 and nonzero density. Existing spacelike results cover the original witness. | B135.2 | 1–2 |
| B | Nonzero Born F₂ from born_check at one interior x and large Q. Open. | W, B135.1 | 1 |
| C | Fix the one-loop scheme, verify the Ward relation and splitting entries, instantiate oneLoop_valid and quarkSelfEnergy_finite. Inputs proved for suitable choices. | scheme choice | 1–2 |
| D | Group regulated cut values, cancel poles, pass to the limit and combine finite power bounds. Open. | none | 2–3 |
| Z | Low orders and vanishing classes. Reuse explicit zeros, Born formulas and kept_of_isDIS. Bound the surviving Born difference. Open transport. | W, C, D | 2–3 |
| S | Struck cuts, projected cuts, UV pole and large-Q difference. Routing and several kernels available. Derive the continued formula and control support edges. | W, C, D | 5–7 |
| L | Ladder exact, target, collinear and nested terms with their subtraction signs. Group the tail before bounding its limit. Open. | W, C, D | 6–9 |
| X | Two vertex orderings with interference cuts. Prove common routing, UV subtraction and real–virtual cancellation within each ordering, then transport the mirror. Open. | W, C, D | 14–20 |
| P | PDF finiteness for both fermion flows and gluon through power two, including ξ = 1. Open. | W, C | 6–9 |
| F | All-Q DIS finiteness using the exact pieces from Z, S, L and X and the scheme's self-energy bound. Open. | Z, S, L, X | 4–6 |
| A | Assemble the graph quantifiers by classification, H1, H2, H3 and the two nonzero conclusions. Open. | B, C, Z, S, L, X, P, F | 1–2 |

**43–64 runs** by summing the rows, compared with 66–91 previously. This removes about a third of the original budget under the direct continuation approach. The largest uncertainty is X. If no uniform bound survives grouping, retain the original X1+X2 route (26–37 runs in place of 14–20, plus any envelope prerequisites). Start D and the scheme audit now. After W, run P and the three nonzero families independently. Ask each family for its all-Q exact identity before specializing to large Q.

## Existing issues

| Issue | Need for this route | Keep available |
|---|---|---|
| #80 | No general low-order dimRegContinuity proof required. | The witness low-order result in WitnessDimReg and its explicit cut reductions for Z. Continuity alone gives no decay rate. |
| #81 | No general photon–gluon fusion comparison required for the quark-only witness. | Prove vanishing from its target leg support. This does not remove the gluon PDF check in P or decide B135.3. |
| #82 | Retain the quark-family calculations for S, L and X. | The unrestricted four-dimensional identification is optional. Reuse the four-order classification in WitnessQuarkTargetLeg. Its DimRegContinuityAt conclusion still needs a rate. |

All three issues retain independent value for the original stronger hypotheses. No closure or statement change is proposed for them here.
