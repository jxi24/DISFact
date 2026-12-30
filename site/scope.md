# Limits and open problems

## What the theorem does not say

- **It is not a derivation from QCD alone.** Power counting (H4, H5) and finiteness (H1) are hypotheses.
- **It is not an all-orders result.** The all-orders statement is written down, but not proved.
- **It is not shown to apply to a proton.** The hypotheses describe a class of target amplitudes.
- **It has no numerical error estimate.** The power \(p\) and the constants are not computed.
- **It is not uniform in \(x\).** Nothing is claimed about the limits \(x\to0\) and \(x\to1\).

## Open problems at one loop

### The gluon channel

The sum over partons formally includes the gluon, but each gluon term is zero in this version. The part of the code that evaluates graphs returns zero for the gluon operator and for photon–gluon fusion. This is a limit of the implementation and says nothing about gluons in hadrons.

It also restricts the targets: for a target with a two-gluon amplitude, the true four-dimensional remainder is not zero while the regulated value is, so H5 can fail. The work is planned in [issue #288](https://github.com/jxi24/DISFact/issues/288).

### Can all hypotheses hold together?

If no target satisfied H1 to H5, the theorem would be empty. For the version of the theorem that replaces H4 and H5 by a weaker condition on the summed cuts, it is proved that a nontrivial model target satisfies all assumptions together (`oneLoop_graphRemainder_hypotheses_nonvacuous`). The same for H1 to H5 is stated as `oneLoop_hypotheses_nonvacuous` and still open ([issue #271](https://github.com/jxi24/DISFact/issues/271)).

### Hypotheses that are stronger than necessary

- H5 excludes targets with a general spin structure. The [weaker version](result.md#three-versions-in-lean) of the theorem removes this at the price of one assumption on the remainder.
- H3 excludes a stable proton whose lowest-order density falls like \((1-\xi)^b\) with \(b\le2\) at large \(x\) ([note](gh:NOTES/h3-decay-study.md)). Typical fits have \(b\approx3\), but some NNPDF replicas fall more slowly.

### Smaller restrictions

| Topic | Now | Status |
|---|---|---|
| Gauge | Feynman gauge | other covariant gauges: [#57](https://github.com/jxi24/DISFact/issues/57) |
| Quark masses | zero | not covered |
| Structure functions | \(F_1\), \(F_2\), photon exchange, unpolarized target | no \(F_3\), no spin dependence |
| Color group | SU(3) | general SU(N) later |

## Where the live list is

The [status page](status.md) lists each unfinished Lean proof and each open blocker. It is updated automatically.
