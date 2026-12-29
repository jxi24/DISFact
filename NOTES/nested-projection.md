# B-6 · Three nested quark projections (#352, F04)

**Recommendation.** Keep B137 (A) for this graph. The two tested cuts show local decay in the sampled collinear limits. The earlier B65 (n) rule gives growing absolute densities when the outer rung becomes collinear first or both scales shrink together. This is numerical evidence about a particular routing in four dimensions. No definition change is proposed.

Run `python3 -I scripts/nested_projection.py` with NumPy. The script uses the [review graph checker](../scripts/review/regions_k4.py) and the [B137 conventions](../scripts/gluon_pointwise.py). It evaluates matrices directly and uses extended precision where NumPy provides it.

## Graph and chains

Follow the quark through T, x, a, cL, b, cR, y, T. The outer rung is x–y with momentum l. The vertex correction a–b carries u across the left photon. Both graphs have four quark–gluon vertices. The double-real cut lies between cL and b, and the real–virtual cut between b and cR. Both cut l. The program checks the DIS conditions and enumerates all six allowed vertex sets for each cut in the review model.

In three asymmetric sets, {T,x}, {T,y} and {T,x,a}, exactly one end of the outer rung is hard. Its K numerator at that vertex gives a factor proportional to γ⁻. The adjacent hard quark line between the rung and the next inner vertex carries projected k−l and also gives γ⁻. Their product vanishes before the propagator prescription is removed. A pair at the far end leaves this product intact. Thus this reduction omits chains containing those sets. It uses the vertex momentum substitution in [RG.11.d5]. Replacing the hard-end numerator by the unprojected l slash would invalidate it.

Number the quark edges from zero starting at T→x. The remaining sets and boundary edges are

| Symbol | Set | Pair | Inflow loops |
|---|---|---|---|
| A | {T} | (0,6) | k |
| B | {T,x,y} | (1,5) | k,l |
| C | {T,x,a,y} | (2,5) | k,l,u |

Write ABC for applying C first, then B, then A. The remainder is

    Γ − A − B − C + AB + AC + BC − ABC.

All eight terms use the same integration variables. B and C share the right end. A is disjoint from both. Hence [RG.11.d7] keeps AC in ABC and C in BC. Momentum substitutions are made even when a pair is skipped. AB and AC both keep A. The control retains only the innermost pair, so AB, AC and ABC lose the projection of the target. In both rules the K mark at b is retained whenever C occurs.

## Evaluation and measure

Use k for the target, r=k−l and v=r−u. The real cut puts h=v+q on shell and leaves w=r+q as a propagator. The virtual cut puts h=r+q on shell and leaves w=v+q. Solve h⁺=|hT|²/(2h⁻) separately after the momentum substitutions of each term. For A use projected k in r. For B use projected r in v. C projects the hard photon block, including the K end û̸/u⁺=γ⁻. The quark projection on a matrix X is γ⁻ tr(γ⁺X)/4. Keep both photon projectors and the spacelike target profile of the B137 test. Common couplings, colour, cut constants and overall phases are stripped separately for each cut. The two cuts are never subtracted from each other.

Take Q=20, x=.2, P⁺=1, l⁺=.18, u⁺=.13. The target spin matrix is γ⁻−.5γ¹+.3γ². Two values of (k⁻,kT) and three azimuth pairs give six samples per point. A γ⁻-only control checks the two rules agree. For the virtual cut fix |uT|²/(2u⁺u⁻)=2.25, away from the pole. This probes a sector of the unintegrated virtual loop, with u⁺ fixed independently.

At fixed positive plus fractions, d²lT=l⁻ dl⁺ dφ cancels the cut Jacobian proportional to 1/l⁻. The second cut gluon works identically. For virtual u the transverse measure contributes u⁻ at fixed |uT|²/(2u⁻) and the propagator contributes 1/u². The remaining on-shell Jacobian is proportional to 1/h⁻. Multiply by l⁻u⁻ for density per d log l⁻ d log u⁻. Take the absolute value **after** the eight-term subtraction and before averaging. A positive fitted power indicates decay along the tested path.

## Results

For (l⁻,u⁻)=(tᵖ,tᑫ), fit seven log-spaced samples from 10⁻³ to 10^(-4.5). Entries are F₁ and F₂ powers in t.

| (p,q) | Real B137 | Real old | Virtual B137 | Virtual old |
|---|---|---|---|---|
| (1,0) | .505, .507 | −.498, −.498 | .507, .508 | −.498, −.498 |
| (0,1) | .994, .997 | 1.001, 1.001 | 1.001, 1.003 | 1.003, 1.003 |
| (1,1) | 1.000, 1.000 | −.500, −.500 | 1.000, 1.000 | −.500, −.500 |
| (1,2) | 1.992, 1.998 | .501, .501 | 2.000, 2.000 | .503, .503 |
| (2,1) | 1.507, 1.510 | −.998, −.998 | 1.511, 1.512 | −.998, −.998 |

A second check sums absolute densities on the boundaries max(i,j)=n of the grid (2⁻ⁱ,2⁻ʲ), with i,j ≥ 0. At n=3,6,9,12 the real F₁ masses under B137 are .000927, .000399, .000139 and .0000474. The old masses grow from 4.29 to 346. The virtual F₁ masses fall from .0125 to .000537 under B137 and grow from 9.90 to 634 under the old rule. F₂ passes the same checks.

## Remaining F04 work

For this routing the first analytic target is a summable bound on the two ordered scale sectors, retaining the A projection throughout the subtraction of the projected ladder. The fitted powers suggest testing a bound proportional to min(u⁻, √(l⁻u⁻)) on compact angular and positive-plus subsets away from other poles. The fits alone cannot establish this bound. Establish uniformity or locate additional singular surfaces before using it.

The samples do not settle soft plus endpoints, the virtual pole or contour limit, UV forests, alternative routings, all cuts, cancellation between graphs, or moving the regulator through the integral. In particular the test does not establish H5 or an integrated two-loop remainder estimate.
