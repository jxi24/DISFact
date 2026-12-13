<!-- section: Conventions (agent a1-coeff, 2026-12-13) -->
- **Q-H2d5-off — off-diagonal branch of [H2.d5] `couplingPow` (`m > j ≥ 1`). OPEN.**

  Affects: [H2.d5] `MSbarScheme.couplingPow` (TODO-def branch), [H2.d4] `pdfRenEps`, and
  `#print axioms` of [P5.1].

  **Facts.**
  - At `k ≤ 2`, `pdfRenEps` only uses `j ≤ m ≤ 1`, so P5.1 never evaluates this branch. The
    branch is first reached at `m = 2` (`k ≥ 4`).
  - The `sorry` still sits in the definition body, so every user of `pdfRenEps` (P5.1 included)
    carries `sorryAx`. Removing it needs either a body for the general case or a definition
    change on the one-loop path.
  - Q-H2d5 fixes `a_s(μ_f) = ρ^{−2ε} Z_a(μ_r)/Z_a(μ_f) · a_s(μ_r)`. Equivalently, with
    `G(a) = a · Z_a(a, ε)`, `G(a_f) = ρ^{−2ε} G(a_r)`. Then `couplingPow j m` is the coefficient of
    `a_r^m` in `(G⁻¹(ρ^{−2ε} G(a_r)))^j`, a formal power-series inversion.
  - `ren.ct` is a single function of `ε` per vertex kind, but the kinds carry their order
    (`ctQQG f j`, `ctQuark f j`, `ctGluon j`, `ctGhost j`, `ctGhostG j`, `ctGGG j`, …). So
    `Z_a = Z_g²` can be built order by order from `ct`. That needs conventions that are not
    settled: which vertex defines `Z_g` (`Z_1F/(Z_2 Z_3^{1/2})` via `ctQQG`/`ctQuark`/`ctGluon`,
    or the ghost or 3-gluon vertex; these agree only through Slavnov–Taylor, which `Valid` does
    not assert), which flavor `f` (`ctQQG f j` may depend on `f`), and how `ct` values relate to
    `Z − 1` (signs; not recorded in `NOTES/questions/`).

  **Options.**
  - (i) Define the branch from `ct` through `Z_g = Z_1F/(Z_2 Z_3^{1/2})` on flavor `0` (or
    flavor-averaged), with power-series inversion. `Valid` may need a flavor-independence or
    Slavnov–Taylor conjunct. This needs the lead to pick the vertex and flavor convention.
  - (ii) Add a field `za : ℕ → ℂ → ℂ` (the order-`j` coefficient of `Z_a`) to `MSbarScheme`,
    with a `Valid` conjunct `IsPurePoleNear (za j · / S_ε^j)`. This changes an approved
    structure.
  - (iii) Keep the TODO-def. Nothing at `k ≤ 2` needs it. P5.1 keeps `sorryAx`, but the `sorry`
    is not on its mathematical path.

  **Recommendation.** (iii) for now. P5.1 is still blocked by [P4], and any filled `coeff` adds
  the higher-order `sorry` branches of [G.37]/[G.38] to its axioms. Then (i), once the lead fixes
  the vertex, flavor and `ct ↔ Z` sign conventions, because it uses only existing data. Not filled
  by agent a1-coeff.

**Decision (project lead, 2026-12-13): option (iii), keep the TODO for now.** The off-diagonal branch
of `couplingPow` stays `sorry` (not evaluated at k ≤ 2); P5.1 is not `sorry`-free until it is filled.
Revisit with option (i) (`Z_g = Z_1F/(Z_2 Z_3^{1/2})` from `ct`) once the vertex, flavor and
`ct ↔ Z` sign conventions are fixed.
