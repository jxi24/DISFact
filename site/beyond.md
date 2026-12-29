# Beyond one loop

Studies for higher orders have started, on paper and numerically. They look for places where the present definitions would fail. None of this is proved.

## What has to change

| Topic | One loop | Beyond | Issue |
|---|---|---|---|
| Power counting | H4 and H5 apply for \(k\le2\) | an all-order form; the textbook argument has no fully rigorous version either (Collins §10.7) | [#47](https://github.com/jxi24/DISFact/issues/47) |
| Remainder | four-dimensional integrand | a renormalized, dimensionally regulated object | [#48](https://github.com/jxi24/DISFact/issues/48) |
| Ultraviolet subtractions | one divergent loop | nested divergences, the forest formula | [#49](https://github.com/jxi24/DISFact/issues/49) |
| Graph values | one hard loop | several loops | [#50](https://github.com/jxi24/DISFact/issues/50) |
| Regions | at most one scale at a time | several scales, overlapping projections | [#52](https://github.com/jxi24/DISFact/issues/52), [#352](https://github.com/jxi24/DISFact/issues/352) |
| Ward identities | up to two longitudinal gluons, abelian mechanism | any number, with the non-abelian identities and ghosts | [#56](https://github.com/jxi24/DISFact/issues/56), [#321](https://github.com/jxi24/DISFact/issues/321) |

## Two examples of what the studies found

**A leading region that the present definition leaves out.** The definition of a region asks for exactly one quark line between the collinear and the hard part. At two loops this removes a leading region ([issue #349](https://github.com/jxi24/DISFact/issues/349)). It has no effect on the one-loop theorem.

**Gluon exchange between two quark lines.** The pure-singlet coefficient, where the photon couples to a different quark line than the target, starts at two loops. Its regions are studied in a [note](gh:NOTES/pure-singlet-regions.md).

## Other processes

Drell–Yan needs a second incoming hadron and an argument for Glauber exchange between the hadrons. In inclusive DIS that part is contained in the hypotheses. The ingredients both processes could share are listed in the [roadmap](https://github.com/jxi24/DISFact/issues/308). This work is parked until DIS is further along.

## Contributing

Open tasks with fixed statements carry the label [`task`](https://github.com/jxi24/DISFact/issues?q=is%3Aissue+is%3Aopen+label%3Atask). How to take one: [contribution guide](gh:CONTRIBUTING-AGENTS.md).
