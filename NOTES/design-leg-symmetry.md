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
structure, and these inherit the tree symmetry. Open: confirm by rewriting the two-point structures
symmetrically (or with an MG5-generated NLO UFO), before treating any row above as a real failure.
