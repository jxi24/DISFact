# F01 · A fixed grouping for forward graphs (#348)

Proposal for review on 8e35e70. The numerical result supports the grouping for hard pure-singlet fusion. A proof that it suffices for arbitrary targets, all regions or every order-four channel remains open. Keep [H4], [H5] and [P5.S.d2] unchanged pending the lead's decisions on #47, #48 and #52.

## A cut-independent key

Use the finite set of forward graphs [RG.12b] at fixed nf and k. Define κ before choosing any cut, routing, momentum, limit, or target amplitude.

* For k ≤ 2 use the tagged pair (k,G) with the actual labelled forward graph. Equality is injective even at k = 0.
* For k > 2 record k and the multiset of field species incident to T, including flavour and particle versus antiparticle. Remove T. Follow the quark propagators, joining the two fermion slots through each quark vertex, including current and counterterm vertices. At each component containing a photon record the multiset of photon flavours and whether a fermion end of that component ran to T. Store the multiset of these records. Equality of the resulting tuples defines a class. Use tagged variants to separate the two branches.

This deliberately forgets more than the order of gluon insertions. Moving an insertion past a photon preserves the record, as does splitting an exchange through a three-gluon vertex or replacing a self-energy by its ghost partner at fixed total power and external data. A bare permutation of gluons on a fixed list of vertices would miss the latter. Keep all closed loops without photons in the sum even though they supply no key entry. Never sort away the colour matrices or exchange fermion signs in the **value** of a graph. External order, labels, symmetry factors and the target tensor are evaluated for each original graph.

Take the image of κ and its disjoint fibres. Within a fibre sum over G and then over all s in cutsOf nf k G [RG.12c]. The two finite sums reindex the original exactly. Equality of keys does not identify loop coordinates. For an integrand bound one needs common phase-space charts, changes of routing with Jacobians and a common regulator on each cancellation group. For different loop counts first apply justified integrations or retain distinct charts. Adding absolute values before the attachment sum would lose the cancellation.

## Pure-singlet fibre

Fix the two-leg quark target of [#350](pure-singlet-regions.md), a fixed photon flavour on a closed quark loop and k = 4. Its record has one component with both photons and no target end. This is one κ-class for the specified flavours. It is distinct from both photons on the open target line and from photons on separate loops. The charge and target-spin normalization are common factors. Reversal and relabelling leave the key unchanged.

The nonzero two-exchange topology has gluon vertices x,y on the target line and a,b on the loop. Fix x left and y right. Anchor the cyclic fermion word at cL. Six orders of the other three vertices and four possible sides of a,b give 24 assignments accepted by the review graph model. In the hard two-body channel, each side needs momentum from its own incoming quark. Without that inflow a component containing the current would have only a spacelike photon to produce positive-energy outgoing lines. Thus a is left and b right. In the two alternating words each photon is isolated on its own side of the loop from its gluon, giving the same obstruction. Four words remain, the 11, 12, 21 and 22 attachment pairs. This support argument uses the ordinary physical cut, away from zero-momentum boundaries. The enumeration is of representatives, not a Lean count of labelled graphs.

### Colour and other partners

With Tr(TᵃTᵇ) = δᵃᵇ/2 and one initial colour average, the common factor is
Σₐᵦ Tr(TᵃTᵇ) Tr(TᵇTᵃ)/3 = 2/3. The photon commutes with the single generator on each side. At this power a connected exchange requires gluon attachments on both fermion lines. Count the insertions on the closed photon loop before tracing.

| Topology at this power | Colour disposition |
|---|---|
| One insertion on the photon loop | Tr(Tᵃ) = 0, including exchanged-line corrections with a ghost pair, gluon pair, quartic tadpole or counterterm. |
| Two on that loop, one on the target and one three-gluon vertex | fᵃᵇᶜ Tr(TᵇTᶜ) = 0. A single ghost vertex closing on itself also vanishes by antisymmetry. |
| Three on the loop and one on the target | Internal gluon contraction gives Σᵦ Tr(TᵃTᵇTᵇ) = 0 by cyclicity and the Casimir identity. |
| Two on each line | Both gluons must connect the lines for connectivity. The four cut products have the common factor above. |

These zeros hold before kinematic integration and do not justify dropping ghosts in other channels. The script checks the generator traces, adjoint contraction and three-gluon zero explicitly. The signed ghost colour tensor multiplies a zero trace here, so this test cannot determine its overall sign. A nonzero nonabelian example and a target Slavnov–Taylor identity (#321) remain separate obligations.

## Numerical test

Run `python3 -I scripts/attachment_classes.py` with NumPy. Use the massless light-cone setup of #350 with x=.2, P⁺=Q, p⁺=.8Q, k⁺=.5Q and kT=(.6,.3). Set W=k+q, r⁺=yW⁺ and rT=ykT+√(y(1−y)W²) eφ. The second particle has momentum W−r. Average 16 equally spaced azimuths at fixed y. The spin sums use explicit Dirac matrices. With B=(P·q)²/Q² the photon projectors are (−g+PP/B)/2 and (P·q)(−g+3PP/B)/(2B), respectively. No extra division by x or Q² is applied.

Compute the interference by a separate bilinear contraction and check the three pieces against the square of the summed amplitude. For the leading approximation evaluate the hard pair anew at collinear k̂ and use Jⁱ−kⁱJ⁺/k⁺ at both target slots per D2. The two-body angle is held fixed. This is a hard-region test of the contracted tensor before integration over fractions and target momenta.

| y | projection | 11 at Q=540 | sum | sum minus D2 | last power of difference |
|---|---|---:|---:|---:|---:|
| .20 | F₁ | 3773946 | 28.68087 | −2.3872e−5 | −2.0000 |
| .20 | F₂ | 2040417 | 21.43924 | −5.0449e−5 | −2.0000 |
| .45 | F₁ | 4136826 | 13.76955 | −7.1946e−7 | −1.9996 |
| .45 | F₂ | 2475873 | 15.47470 | −5.6713e−5 | −2.0000 |
| .70 | F₁ | 3981317 | 18.63855 | −7.0490e−6 | −2.0000 |
| .70 | F₂ | 2289264 | 17.42230 | −5.4175e−5 | −2.0000 |

Q runs through 20, 60, 180, 540. The last power is log of the absolute ratio between the last two values divided by log 3. Across all six rows the singleton 11, singleton 22 and combined interference have powers between 1.9999 and 2.0001. The full class has power zero to four decimals. Doubling the azimuth grid at 540 changed the full and projected values by less than 7e−13. The singleton control fails the constant-power test. Keeping the uncorrected transverse target gives a constant with the wrong coefficient, smaller than D2 by a factor 2.92. The measured Q⁻² rate is after azimuthal averaging. No pointwise or endpoint bound follows.

## Proposed F01 text

> At powers through two retain the current graph and cut indexing. At higher powers use the finite fibres of κ above. On each common chart first add the signed cuts and attachment partners with their physical colour factors and UV forest terms. State the local approximation and dominance assumptions on this sum, with a separate scale for each nested virtuality. For two independent scales cover both orderings and their common boundary without double counting. Require compatible approximations on overlaps and a regulator-independent integrable majorant after the local cancellations. Retain subdivergence counterterms at the same ε as the parent terms. Justify removing the cut prescription and continuing to a punctured ε-neighbourhood before taking ε → 0 at fixed large Q. Derive the class remainder estimate, then reindex the finite class sum. Prove the UV comparison separately. Do not assume matching or the final power estimate.

For example, if the inner virtual subgraph contributes p/ε and its outer approximation is C₀+εC₁, retaining the outer factor through the subtraction preserves pC₁. This is the same bookkeeping obstruction as B170. A complete two-scale forest demonstration, uniform domination and approval of Q10 and Q12–Q14 are still needed. This proposal supplies the grouping part of F01. The finite-sum argument specializes by singleton fibres to the existing graph sum without editing the k ≤ 2 proofs.
