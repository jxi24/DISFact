# Oracle scripts (tests only)

Numerical/symbolic cross-checks of the Lean graph values. Nothing here enters Lean as an axiom or
as unchecked data (plan-wave3, option 1B). Requires `pip install sympy`.

| Script | What it checks |
|---|---|
| `dirac_d.py` | exact `d`-dimensional Dirac traces (Q2 conventions); `python3 dirac_d.py` runs self-tests |
| `vertex_lf.py` | phase-C one-loop quark vertex in light-front form (residue in `l⁻`, transverse closed forms, Beta functions in `x`) against the textbook massless form factor `−C_F(2/ε² + 3/ε + 8)`; prints the `x`-integrand used in the Lean library (`DISFact/Graphs/PartonicVertex.lean`) |

Run from this directory: `python3 vertex_lf.py`.
