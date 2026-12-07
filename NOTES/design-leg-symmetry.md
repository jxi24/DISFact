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
