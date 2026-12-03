# Oracle scripts (tests only)

Numerical/symbolic cross-checks of the Lean graph values. Nothing here enters Lean as an axiom or
as unchecked data (plan-wave3, option 1B). Requires `pip install sympy`.

| Script | What it checks |
|---|---|
| `dirac_d.py` | exact `d`-dimensional Dirac traces (Q2 conventions); `python3 dirac_d.py` runs self-tests |
| `vertex_lf.py` | phase-C one-loop quark vertex in light-front form (residue in `l⁻`, transverse closed forms, Beta functions in `x`) against the textbook massless form factor `−C_F(2/ε² + 3/ε + 8)`; prints the `x`-integrand used in the Lean library (`DISFact/Graphs/PartonicVertex.lean`) |

Run from this directory: `python3 vertex_lf.py`.
| `real_qg.py` | phase-C one-loop partonic `F₂` for a quark target, in Mellin moments `N = 2, 3`, exact in `ε`. It combines real `γ*q → qg` (d-dim traces, `−g` polarization sum, E2 sphere phase space, `y`/`z` Beta functions, Q9 `d`-dim projectors) with the virtual `2F_V`. Poles cancel against the collinear counterterm, and the finite part equals the textbook `C⁽¹⁾_{2,q}` for pure-pole `Z⁽¹⁾`. With `S_ε` × pole it differs by `(ln 4π − γ_E)P_qq`: `NOTES/blockers.md` B20. Takes ~10 min. |
