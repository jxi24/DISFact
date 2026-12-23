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

DISFact's Wilson-line/eikonal vertices, PDF operator vertex, project-specific
counterterm vertices and target blob need their own arguments for #97.
For Wilson lines the argument must account for path ordering, including ordered
colour factors and denominators when several gluons attach.

## FeynRules SM_NLO tree and UV vertices

The project lead approved checking the FeynRules SM_NLO UV vertices on
2026-12-07. Run the checker on its UFO directory with no flag for the tree
vertices or with `--ct` for UV. The UV run reads 30 counterterm records,
drops 9 R2 vertices and excludes any `R2GC_*` term. It sums colour × Lorentz ×
coupling over the loop-particle entries at each Laurent power independently.
Of the 21 UV vertices, 18 have no identical pair.

| UV vertex | Outgoing particles in UFO order | Swaps (1-based) | Result |
|---|---|---|---|
| V_10 | g g g | 12, 13, 23 | Fail 12 and 23 at ε⁰, and 12 and 13 at ε⁻¹ with independent external momenta |
| V_11 | g g g g | All 6 pairs | Fail 12, 23 and 24 at ε⁰. Pass all other comparisons |
| V_30 | g g | 12 | Fail at ε⁻¹ and ε⁰ |

Each row below gives an exact component of `V(swapped) − V` at the first
seeded momentum-conserving sample that witnesses the failure. The component
indices are zero-based. The symbol `I` is the imaginary unit.

| UV vertex | Swap | Laurent power | Colour indices | Lorentz indices | Evaluated difference |
|---|---|---|---|---|---|
| V_10 | 12 | 0 | (0,1,2) | (0,0,1) | `−1729/(256π²)` |
| V_10 | 23 | 0 | (0,1,2) | (0,0,1) | `−5213/(256π²)` |
| V_11 | 12 | 0 | (0,1,0,1) | (0,1,1,0) | `−13097943 I/(50176π²)` |
| V_11 | 23 | 0 | (0,1,0,1) | (0,1,1,0) | `741393 I/(50176π²)` |
| V_11 | 24 | 0 | (0,1,0,1) | (0,1,1,0) | `−31879899 I/(25088π²)` |
| V_30 | 12 | −1 | (0,0) | (0,0) | `−1325 I/(8π²)` |
| V_30 | 12 | 0 | (0,0) | (0,0) | `−923525 I/(972π²)` |

- V_10 uses `p = ((−3,4,2,−8),(9,−9,8,−8),(−6,5,−10,16))`,
  `q = (−9,−1,2,−9)` and `(G, MB, MT) = (2,8,8)`.
  At the same component, the independent-momentum ε⁻¹ differences for
  12 and 13 are `−G³(p1_1+p2_1+p3_1)/(8π²)` and
  `−G³(p1_1+p2_1+p3_1)/(16π²)`. With momentum conservation the
  pole uses `VVV1 + 51 VVV3 = 44 VVV2` and passes all three swaps.
- V_11 uses `p = ((−3,2,−7,9),(−2,−9,−5,−9),(−5,6,−9,9),(10,1,21,−9))`,
  `q = (7,6,−9,−8)` and `(G, MB, MT) = (9,8,7)`.
- V_30 uses `p = ((5,−9,5,0),(−5,9,−5,0))`,
  `q = (7,−8,−4,8)` and `(G, MB, MT) = (5,9,1)`.

The scope is the exported four-dimensional index and momentum structure
with `FourMomentum(Internal,1)` held fixed under external-leg exchange.
The export uses on-shell masses. The symmetry test concerns the tensor
structure independently of the renormalization scheme.

The 119 parseable tree records contain the same repeated-species channels
and pass the same 44 swaps as MG5. The FeynRules IDs through V_37 for these
channels agree with the MG5 IDs in the first table. The remaining IDs are
V_58, V_60, V_62, V_64, V_76, V_77, V_78, V_79 and V_80, respectively, for
MG5 V_49, V_51, V_53, V_55, V_66, V_67, V_68, V_69 and V_70.

Comparing unordered particle names with multiplicity, all 119 parseable
FeynRules channels occur in MG5. The 34 additional MG5 channels are the
following, using UFO names.

| Boson | Additional particle pairs in MG5 |
|---|---|
| W+ | c~ d, t~ d, u~ s, t~ s, u~ b, c~ b |
| W− | Charge conjugates of the W+ pairs |
| G+ | c~ d, t~ d, c~ s, t~ s, u~ b, c~ b, e− ve~, mu− vm~ |
| G− | Charge conjugates of the G+ pairs |
| H and G0 | e+ e−, mu+ mu−, c~ c for each boson |

The gluon ghost has PDG codes ±82 in FeynRules and ±9000005 in MG5.
FeynRules also emits six malformed tree records (V_120–V_125) and six malformed
coupling records (GC_124–GC_129) containing unexpanded Mathematica expressions.
The checker reports those records as parse errors and returns a nonzero exit status.

**Lead assessment (2026-12-07), not a conclusion.** The UV failures are probably artifacts of this export,
not a real asymmetry. The FeynRules SM_NLO `lorentz.py` writes the two-point structures with one leg's
momentum only (`P(1,2)*P(2,2)`, which assumes `p₁ = −p₂`), uses scalar or rank-mismatched structures (`VV1 = '1'`,
`VV2 = P(1,2)` on a two-vector vertex), and carries a non-standard `FourMomentum(Internal,1)` in VV8/VV9. The
failing ε⁰ terms come with heavy-quark (MB, MT) couplings, i.e. the decoupling finite parts. With momentum
conservation the V_10 pole is symmetric. The MS-bar counterterms DISFact actually uses are `δZ ×` tree
structure, and these inherit the tree symmetry.

**Result (2026-12-07).** Neither follow-up UFO reproduced the original finite
failures. The recorded SM_NLO finite witnesses vanish at `q = 0`, and the two-point
pole witness also vanishes at `q = 0` with `p₂ = −p₁`. This diagnoses dependence
on holding the export's internal momentum fixed in those components. It does
not specify the correct routing for the original export. SM5F_NLO confirms
the momentum-conservation explanation for its two- and three-gluon tensors
but has a separate, momentum-independent four-gluon **pole** asymmetry in
its exported UV sum. MG5's three- and four-gluon counterterms pass at both
Laurent orders. The comparison supports treating the PR #100 failures as
export-specific for #97. The SM5F_NLO four-gluon pole remains a counterexample
to treating arbitrary UFO UV records as symmetric.

### FeynRules SM5F_NLO (2018-05-09)

Run `scripts/ufo/fetch_nlo_models.sh .` in a worktree with fresh download
directories. Then run
`python3 -I scripts/ufo/check_leg_symmetry.py .ufo-sm5f-nlo/SM5F_NLO` and repeat
with `--ct`. The 119 tree vertices pass all 44 swaps. The UV run checks 38
records after excluding 53 R2 records. Three UV records have identical legs.

| Channel | UV record | Independent external momenta | With momentum conservation |
|---|---|---|---|
| g g | V_91 | Swap 12 fails at ε⁻¹ and ε⁰ | Pass at both orders, including the symmetric rewrite |
| g g g | V_54 | Swaps 12 and 13 fail at ε⁻¹. All three pass at ε⁰ | All three pass at both orders |
| g g g g | V_55 | Swaps 12, 13, 24 and 34 fail at ε⁻¹. All six pass at ε⁰ | Same result |

For V_91 the one-leg tensors are `P(1,2)*P(2,2)` and
`P(-1,2)**2*Metric(1,2)`. Replacing each by the average of its leg-1 and
leg-2 versions preserves every component at `p₂ = −p₁`. With the same
coefficients, the rewrite passes the symbolic independent-momentum check
and all three momentum-conserving samples at both orders. For example, at
`p₁ = (0,1,0,0)`, `p₂ = (0,2,0,0)`, `(G, MT, MU_R) = (2,8,4)`, the raw
swap difference at colour `(0,0)` and Lorentz `(0,0)` is `I/(2π²)` at ε⁻¹
and `−I log(2)/π²` at ε⁰. Both differences are zero after the rewrite.

For V_54, the independent-momentum pole witnesses for 12 and 13 are the
same `−G³ Σᵢ pᵢ,₁/(8π²)` and `−G³ Σᵢ pᵢ,₁/(16π²)` as in V_10.
All components pass after substituting `p₃ = −p₁ − p₂` symbolically.

The V_55 pole residuals below use zero-based colour indices `(0,0,3,3)`
and `(G, MT, MU_R) = (9,8,7)`. There is no external or internal momentum
in these residuals.

| Swap | Lorentz indices | V(swapped) − V at ε⁻¹ |
|---|---|---|
| 12, 34 | (0,1,1,0) | `−2187 I/(32π²)` |
| 13, 24 | (0,0,0,0) | `−6561 I/(32π²)` |

For the 12 and 13 witnesses, the light-quark group, top group and
all-quark group contribute in the ratio `−1 : −1 : +1`. The net pole
differences are unchanged when `MT = 0`. Thus the asymmetry is already
present in the Laurent pole of the supplied tensor, independently of
momentum conservation and the finite heavy-quark decoupling logarithm.

### MadGraph5_aMC@NLO v3.6.0 `models/loop_sm`

Run `python3 -I scripts/ufo/check_leg_symmetry.py .ufo-loop-sm` and repeat with
`--ct`. The 130 tree vertices pass all 44 swaps. Of 103 CT records, 74 are R2,
3 are `UVmass`, and 26 are `UV`. Two of the 26 have identical legs. The UV
checker expands the `CTParameter` references in each coupling before comparing
Laurent coefficients.

| Channel | UV record | Result |
|---|---|---|
| g g | `G.counterterm` on the gluon particle | No two-point `CTVertex`. Swapping the identical scalar external-leg weights gives zero difference at ε⁻¹ and ε⁰ |
| g g g | `V_UV1eps3G` | All three swaps give zero at ε⁻¹ and ε⁰, with independent or conserving momenta |
| g g g g | `V_UV4G` | All six swaps give zero at ε⁻¹ and ε⁰ |

For the gluon particle, the scalar per-leg weight was read from its three
`GWcft_UV_{c,b,t}` references. At `(G, TF, MC, MB, MT, MU_R) = (2,½,0,0,8,4)`,
it is `−1/(12π²)` at ε⁻¹ and `log(4)/(12π²)` at ε⁰. MG5 attaches
the same weight to either gluon in its Born counterterm construction. The
three- and four-gluon UV vertices include heavy-quark decoupling logarithms
as scalar factors of the symmetric full tree colour–Lorentz tensor.
[MG5 wavefunction counterterm construction](https://github.com/mg5amcnlo/mg5amcnlo/blob/3.6.0/madgraph/loop/loop_diagram_generation.py#L1285-L1331)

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
also uses the near flag to find the gluons seen by an uncut segment (B94, 2026-12-22). GE.E9d
includes each operator-rooted walk's own cut endpoint and terminates there.
In the original B45 example, the walks are now `[3, 7]` and `[5]`. The
colour component and vertex scalar agree after the slot swap, and the
propagator still reads the same gluon momentum when the segment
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
