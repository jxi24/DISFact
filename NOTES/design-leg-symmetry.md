# Identical-leg symmetry of the SM UFO (issue #97, route 1)

The SHA-256-verified MG5 v3.6.0 `models/sm` UFO has 153 vertices. The
[checker](../scripts/ufo/check_leg_symmetry.py) passed all 44 transpositions across
20 vertices. The other 133 vertices have no identical pair. There are no repeated
fermion or ghost species at a vertex in this model.

| UFO vertex | Outgoing particles in UFO order | Swaps (1-based) | Result |
|---|---|---|---|
| V_1 | G0 G0 G0 G0 | All 6 pairs | Pass |
| V_2 | G0 G0 G− G+ | 12 | Pass |
| V_3 | G− G− G+ G+ | 12, 34 | Pass |
| V_4 | G0 G0 H H | 12, 34 | Pass |
| V_5 | G− G+ H H | 34 | Pass |
| V_6 | H H H H | All 6 pairs | Pass |
| V_7 | G0 G0 H | 12 | Pass |
| V_9 | H H H | 12, 13, 23 | Pass |
| V_10 | a a G− G+ | 12 | Pass |
| V_36 | g g g | 12, 13, 23 | Pass |
| V_37 | g g g g | All 6 pairs | Pass |
| V_49 | W− W+ G0 G0 | 34 | Pass |
| V_51 | W− W+ H H | 34 | Pass |
| V_53 | a a W− W+ | 12 | Pass |
| V_55 | W− W− W+ W+ | 12, 34 | Pass |
| V_66 | Z Z G0 G0 | 12, 34 | Pass |
| V_67 | Z Z G− G+ | 12 | Pass |
| V_68 | Z Z H H | 12, 34 | Pass |
| V_69 | Z Z H | 12 | Pass |
| V_70 | W− W+ Z Z | 34 | Pass |

In [Q-UFO](questions/Q-UFO.md), the species and momentum of every slot are
outgoing. Identical means equal signed PDG code, which distinguishes fermions
from their antifermions. Exchange both legs' momenta and every external colour,
Lorentz and spinor index together, with the outgoing signs preserved. Dummy
indices are summed. The full `Σᵢⱼ couplingᵢⱼ · colourᵢ · Lorentzⱼ` has exchange
sign +1 for bosons and −1 for identical Grassmann-odd fields.

The check compares all components in four dimensions with symbolic momenta and
coupling parameters, then repeats in exact arithmetic at three seeded off-shell
momentum samples with zero total momentum and sampled couplings. In V_36, colour
and Lorentz each change sign. V_37 needs the sum of all three terms and the SU(3)
Jacobi identity. Fresh generator output matches the checked-in `SM.lean` gluon
definitions, including the map from UFO slot `i` to Lean slot `i - 1`.

A full vertex from an action is the Fourier transform of its functional
derivative in the leg fields, evaluated at a common background. Mixed
derivatives in identical commuting fields commute, including their spacetime
and internal labels. Those in identical Grassmann-odd fields anticommute with a
consistent left/right derivative convention and ordering of external fermions.
This assumes the derivatives exist as distributions, all contributions at the
chosen order are included, and Fourier, amputation and normalization conventions
are applied uniformly to identical legs. It applies to the full vertex tensor.

DISFact's Wilson-line/eikonal vertices, PDF operator vertex, counterterm vertices
and target blob are outside the UFO check and need their own arguments for #97.
For Wilson lines the argument must account for path ordering, including ordered
colour factors and denominators when several gluons attach.

## DISFact vertices outside the UFO

Species are the outgoing `FieldKind`s of [G.4]. A quark and antiquark of one
flavour occupy distinct slots. The counterterm rows inventory all remaining
kinds from [G.6] and [G.7]. Their detailed symmetry checks are separate work.
The ordinary `current` uses the theory's charge and an external photon.
N.R4 relates it to the UFO photon vertex at the SM charges, and its two
graph legs have distinct species.

| Vertex | Identical legs | Result | Lean lemma or reason |
|---|---|---|---|
| `eikonalG` | Two eikonal ends, with one gluon | Operator-rooted walks stop at the cut. At a vertex with opposite near flags, the colour entry is independent of slot enumeration. Unrooted vertices are permitted by [G.21]. | `GE.eikNext_slots_swap`, `GE.eikonalColor_slots_swap`, `GE.eikNear_oneEmissionPdf` ([B45](blockers/B45.md), [B46](blockers/B46.md)) |
| Wilson line with several gluons | Gluons at distinct vertices | A complete sum over attachment orders is Bose symmetric with the ordered colour and momentum factors included. Each graph has a particular attachment order. | `GE.eikonalOrderingSum_reindex` |
| `pdfOp` (quark, antiquark, gluon) | None. One parton and one eikonal end per side | Each slot is unique. Colour joins the parton to the eikonal end, and the joint quark/antiquark spin factor uses the two sides and the fermion flow. The gluon operator spin rule is still pending. | `GE.pdfOp_signatures_nodup` (GE.E13a, GE.E25, GE.E32, GE.E32c) |
| `ctCurrent`, `ctQuark` | None. Quark and antiquark | Distinct species fix the line slots. The current uses the external photon, and the quark insertion uses the outgoing quark momentum. | N.R2, GE.E24i |
| `ctGhost`, `ctQQG`, `ctGhostG` | None. Ghost/antighost or quark/antiquark, plus one gluon for the cubic kinds | No identical-slot exchange. Current model has no rule for these kinds. | `Model.SM.lineRule`, `Model.SM.bosonRule` |
| `ctGluon`, `ctGGG`, `ctGGGG` | Two, three, four gluons respectively | Current model has no counterterm tensor for these kinds. | `Model.SM.lineRule`, `Model.SM.bosonRule` |
| `target` | Repeated species if allowed by the graph, such as gluons on the same side | B34 (a) resolves the tree PDF's order. The approved G.29 exchange law requires a decision on the H3 reweighting interface. | GE.E11/GE.E11a, [B45](blockers/B45.md), [B46](blockers/B46.md) |

### Wilson-line slots and graphs

The expansion uses one `eikonalG` vertex per gluon. GE.E32b takes the unique
gluon slot for the Lorentz contraction, and GE.E25 uses the two Wilson-line
ends as the row toward infinity and column toward the operator. GE.E9c takes
the other end of the incidence pair and hence gives the same step if its two
same-species slots are enumerated in reverse. The colour factor is independent
of that enumeration when exactly one of the ends has the near flag. GE.E32d
also uses the near flag to choose the momentum on an uncut segment. GE.E9d
includes each operator-rooted walk's own cut endpoint and terminates there.
In the original B45 example, the walks are now `[3, 7]` and `[5]`. The
colour component and vertex scalar agree after the slot swap, and the
propagator still uses the transported near-end momentum when the segment
labels are exchanged (`GE.eikonalColor_oneEmissionPdf_relabel`,
`GE.eikLinesD_oneEmissionPdf_relabel`). The
unrooted eikonal cycle in B46 shows why the near flags are insufficient to
orient every segment and emission in the current PDF graph class.

In GE.E26a, GE.E25 and GE.E32d are evaluated on an individual graph.
GE.E32e/GE.E32f sum numerator choices for that graph. A full ordering sum
can be reindexed by composing each ordering with the same permutation of
the input gluons. The ordered Wilson-line propagators use cumulative segment
momenta, and the colour matrices multiply along the path. Both are carried
with the ordered gluon data in this reindexing. Establishing that a particular
graph sum supplies every ordering with the required weight is a separate
step for issue #97.

### Target-leg order

GE.E11 passes each leg's species, cut side, signed or mapped momentum, spin
and colour to `T.amp`. GE.E26 and GE.E26a multiply by that value inside the
index sum. Their current chain branches require two target half-edges and use
the quark flow. The general target-factor interface also applies to larger
blobs, including identical gluons. The unrestricted leg-list order in G.29
and the same-side counterexample in B45 prevent a general exchange proof
from H3.

B34 (a) puts left legs first and carries momenta and labels with them. That
suffices when there is one leg per side. The within-side order for PDFs and
the order for DIS still come from `hList`. B45 approves an exchange law on
identical same-side legs. B46 records why the arbitrary weights in H3.2 and
H3.3 need a separate decision before that law can be installed.
