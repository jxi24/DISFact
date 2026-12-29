# Does `GraphRemainderSuppressed` hold for generic targets? (#342)

Marks: [L] read in the Lean source, [P] paper argument, [N] numerical. Nothing here is proved in Lean, and no Lean file changed.
"Generic" means: the small (`γ⁻` contraction) component of `T` is not 0 at `k⁻ = 0`, which H3 allows and where H5 `integrable` fails (B103).

## Answer
- **Vertex graph: yes** [N]. Cuts, region terms and UV value together have a finite limit `ε → 0` that falls like `(m/Q)² ln Q`. The mass gap changes nothing essential.
- **Cat's-ears vertex: only if the small-`k⁺` exponent of H3 is large enough** [N, P]. The limit is finite at each `Q`, but falls like `(m/Q)^{4e−2}` times logs, `e` = the exponent `η`
  of H3 `decay`. It is suppressed for `e > 1/2`, not for `e = 1/2`. The singularity at `k⁻ = 0` is not the cause; the region `k⁺ ~ m²/Q²` is.
- **`η → 0`: the limit exists for `Re ε < 0`, which is what `limCont` uses.** Doing `ε → 0` first gives a different finite number [N, P].
- **H1 and nowhere smooth amplitudes: yes for the two-quark amplitude, no for the four-quark amplitude** [P]. Details and limits below.

The earlier loop-model test named in the issue is not in the repository (searched `NOTES/`, `scripts/`). The model here was built anew from the definitions.

## What Lean defines [L]
- `remainderValueDExt` = `evalD` of `Γ − Σ_R C_R Γ` minus `remainderUVValueD` (`Regions/Hypotheses.lean`).
- `termEvalDBare` (`Graphs/GraphExpr.lean`), exact graph with one hard loop: `l⁻` (and blob `k⁻` if free) at fixed `l⁺, l_T` and `i0 = η`; then `l_T` by `radialDimReg`; then `l⁺` by `endpointDR`;
  then the blob variables; then `limCont`: the limit `η → 0⁺` is taken at `Re ε < 0` and continued to `ε = 0`.
- `uvSubValueD` is iterated at fixed `l⁻`. Its value is `P(ε)/ε · ∫∫dl⁻ A₀` ([R.15a.3.h9]). I use the covariant value of `∫dl⁻A₀`, tested in B103, not proved for all graphs.
- So no joint absolute convergence in `(k⁻, l⁻, l_T)` is asked for. The `1/|k⁻|` of H5 belongs to the four-dimensional integrand at fixed `l⁻`, not to this value.

## Model
`P⁺ = m = μ = 1`, `x = 0.3`, Feynman gauge, `T = φ(k) τ̸`; `τ = (1,0,0)` leading, `(0,1,0)` small, `(0,0,k_T)` transverse. Contractions: `−g_{μν}/4` ("g") and `4x²P_μP_ν/Q²` ("PP"), divided by the tree density `f(x)`.
- Generic: `φ = ξ(1−ξ)³ u e^{−u−k_T²}`, `u = −k² ≥ 0`. It is not 0 at `k⁻ = 0`. Gap: `u` in front replaced by `(−2k⁻(1−ξ) − ξ)₊`, i.e. support `k⁻ ≤ −ξM²/(2(1−ξ)P⁺)`, `M = 1`.
- Vertex graph `vertexLeft`: virtual cut `δ(K²)V(ε)`, real cut `−(K²)^{−1−ε}J`; `E` = both cuts minus the UV value. `R1`: collinear part `T`. `R2`: collinear part `T` + gluon. Nested term 0 ([P4.h13.reg.g1] [L]).
- The integral is regulated and signed. For the outer integral I use `k⁻` instead of `k⁺`; at `Re ε < 0` this is Fubini [P]. After the poles cancel, `ε = 0` is taken under the outer integral [P].

## 1. Vertex graph [N] (`scripts/generic_targets_vertex.py`, about 70 s per target; library `generic_targets_lib.py`)
Projection g, divided by `f(x)`:

| Q | generic: lead | small | k_T | gap: lead | small | k_T | control, no R2 (generic) | control, no regions |
|---|---|---|---|---|---|---|---|---|
| 4 | 9.22e-1 | 2.84e-2 | 1.95e-1 | 1.02 | 2.37e-2 | 1.24e-1 | 1.134 | −7.08 |
| 16 | 9.73e-2 | 4.14e-3 | 2.37e-2 | 1.06e-1 | 3.65e-3 | 1.61e-2 | 0.309 | −12.93 |
| 64 | 8.55e-3 | 3.84e-4 | 2.09e-3 | 9.53e-3 | 3.52e-4 | 1.49e-3 | 0.220 | −18.06 |
| 128 | 2.38e-3 | 1.11e-4 | 5.96e-4 | 2.74e-3 | 1.03e-4 | 4.31e-4 | 0.214 | −20.58 |

- Local powers of `1/Q` rise slowly from 1.2–1.6 to 1.8. `Q²L = a + b ln Q` describes them, generic: `4.6 + 7.3 ln Q` (lead), `−0.13 + 0.47 ln Q` (small), `0.2 + 2.3 ln Q` (k_T). A `ln²` term is not needed.
- PP: small and k_T components also `Q^{−2} ln Q` (8.0e-4 and 2.3e-3 in size at `Q = 128`); the lead component is `Q^{−4}` up to logs.
- **Poles.** The `1/ε` poles cancel between `R1` (1.8 alone) and `R2` to 1e-12. The final-state pole cancels between the two cuts of `E`.
- **Controls fail as they must.** Without `R2` the result goes to the constant 0.21: leading power. Without `R1` or without both it grows like `ln Q`.
- **Error.** Change of `E` with a finer grid: 4e-5 (generic), 1e-5 (gap), absolute. At `Q = 128` that is 2 % of the generic lead entry. The other components were not refined separately.

## 2. Cat's-ears vertex [N] (`scripts/generic_targets_catears.py`, 26 s)
No region (`¬Keep`), so the remainder is the graph minus the UV value. `T` = product of four leg functions `|k_j⁺|^{e−1}(1−|k_j⁺|)² e^{−|k_j²|−k_T²}`, `τ = (1,1,0)`; nonzero at `k⁻ = 0`. `|L|` in model units:

| | virtual Q=8 | 32 | 128 | 256 | last power | real cut (p² > 0) last power | tree, last power |
|---|---|---|---|---|---|---|---|
| e = 1 | 59.2 | 6.25 | 0.534 | 0.151 | 1.82 | 2.00 | 4.00 |
| e = 0.75 | 2.18e3 | 8.97e2 | 3.05e2 | 1.72e2 | 0.82 | 1.00 | 3.00 |
| e = 0.5 | 1.07e5 | 1.71e5 | 2.31e5 | 2.60e5 | −0.17 | 0.00 | 2.00 |

- **Why** [P]. The two legs satisfy `k − p = −q`. Both virtualities are `O(m²)` only if `k⁺` or `p⁺` is `O(m²/Q²)`. That gives `Q^{−2e}` per photon vertex, so `Q^{−4e}` for the tree. In the loop, terms such as
  `(τ·k) k^μ/M²` have `k⁻ ~ Q²/P⁺` and add a factor `Q²` when `τ⁺ ≠ 0`. Result `Q^{2−4e}` times logs.
- H3 bounds every spin component by the same function and allows any `0 < e ≤ 1`, so on paper such a `T` is admitted. I did not check a complete H3 or H1 proof for it (nor its antisymmetrization, `amp_exchange`).
- If confirmed, `GraphRemainderSuppressed` is false for such targets with `e ≤ 1/2`. It is a hypothesis, so no theorem becomes false; the theorem does not apply to them. **Decision for the project lead:** say so in the docstring,
  or constrain `e` or the wee spin components. This touches `decay`, so coordinate with #366.
- **What `e > 1/2` means** [P]. For the two-quark amplitude H3 allows `f⁰ ~ ξ^(2e−3)` (`NOTES/pdf-sets.md`), so `e > 1/2` says that `f⁰` grows more slowly than `ξ^(−2)`, i.e. that the momentum integral `∫ξ f⁰ dξ` converges
  at small `ξ`. The fitted sets grow at most like `ξ^(−1.38)`, which needs only `e ≤ 0.81`. So the clause `1/2 < η` in place of `0 < η` would exclude no realistic quark PDF.
- Dropping the UV value leaves the pole `(tree)/ε`, not 0: no finite limit (failing control). A mass gap does not act: the total momentum of the two legs is fixed to `−q`.
- The different cuts contain `T` at unrelated arguments (H3), so I bound each cut and do not add them. One virtual cut and the two real cuts of its loop were computed; the `q → −q` ones follow by symmetry [P].
- Error: 1e-2 relative at `e = 0.5`, 3e-3 at 0.75, 6e-4 at 1.

## 3. The step `η → 0` [N, P] (`scripts/generic_targets_order.py`, 8 s; one outer point, `Q² = 25`)
- `Re ε < 0`: `|S(η) − S(0)| ∝ η^{−Re ε}`: fitted powers 0.400 at `ε = −0.4`, 0.200 at `ε = −0.2`, both for one cut and for the sum. The limit exists, and its continuation to `ε = 0` is the limit used in section 1:
  1899.7 (extrapolated) against 1899.6; −1.3676 against −1.3676; −174.78 against −174.78.
- `ε → 0` first, then `η → 0`: the sum over cuts is finite (`ln η` cancels), but differs by `−∫₀¹dy (n₀/G₀) ln(y(1−y))`: computed −784.73, −0.15109, −21.638; predicted the same to all digits shown.
  Reason [P]: `iη` shifts uncut lines but not cut ones. For this graph the orders do not commute, so `limCont` must not be replaced by the other order. Whether the difference cancels against the region terms: not checked.

## Method checks [N]
- On-shell vertex: Laurent coefficients −2, −3, −8, the known form factor `−(2/ε² + 3/ε + 8)`.
- Lean order `l⁻, l_T, l⁺` against Feynman parameters, eight cases at `ε = −1.3, −1.6`: relative difference ≤ 4e-6. So no contribution is lost at the ends of `l⁺`; near `ε = 0` by continuation [P].

## 4. Does H1 exclude targets that are nowhere smooth?
**Lean text** [L]. `ContinuesPiece r f A H G`: `MeromorphicOn G univ`, and off a discrete subset of `H` the piece is integrable and equals `G`. The inner integral `radialDRAny (f v)` is 0 unless `RadialAdmissible (f v)`, which asks for
expansions `Σ c ρ^α` (finitely many complex `α`) at `ρ → 0` with remainder `O(ρ^N)` **for every `N`**. In a real cut `k⁻` is fixed by the cut lines, `k⁻ = (v² + ρ²)/(2l⁺) + … − q⁻`, so `f v` contains `T` as a function of `ρ²`.

**Consequence** [P]. If `k⁻ ↦ T` has no one-sided power expansion of every order at almost every `k⁻`, then `f v` is not admissible for almost every `v`, and the real cut has the value 0. This is true for lacunary (Weierstrass-type)
Hölder functions with growing frequency gaps, which H3 `holder` allows. An amplitude that is only finitely often differentiable at almost every point is affected in the same way.

- **Two-quark amplitude: yes, H1 excludes it, if the tree density is not 0.** The virtual cut does not see the problem, because there `T` does not depend on `(v, ρ)`. It keeps its final-state pole, and nothing cancels it. For the vertex graph
  the coefficient of `1/ε`, divided by `f(x)`, is 3.0, 8.3, 13.8, 19.3 at `Q = 4, 16, 64, 256` [N]: it grows by 4 per unit of `ln Q`. The other pole terms (struck-line self-energy, counterterms) are independent of `Q` relative to Born, so they cannot
  cancel it at all `Q > 0`, and `FiniteFor.dis_finite` asks for all `Q > 0`.
- **Four-quark amplitude: no.** The cuts of the cat's-ears loop have no final-state pole (`p² ≠ 0` almost everywhere). The real cuts become 0 without a trace in H1. The lost part is power suppressed for `e > 1/2` (section 2).
- **Open.** Targets that are bad only on part of the `k⁻` range, and targets whose missing poles cancel by a special choice of `T`.

**PROPOSAL (project lead decides).**
1. Recommended: no change of H3. Add to the docstrings of `FiniteFor` and H3 that the regulated value presupposes power expansions of `T` in `k⁻` at almost every point, and that H1 enforces this only for the two-quark amplitude.
2. If a clause is wanted: "for all legs, spins, colours and almost every configuration, the amplitude as a function of the minus components has at that point one-sided power expansions of every order". Not `C^∞` everywhere:
   the ramp `min(1, max(0, −k⁻))` of `SpacelikeWitness` [L] would violate that, while it satisfies the almost-everywhere form [P].

## Not checked
- The Lean evaluator itself; ladder, struck-line and gluon-target graphs; `x ≠ 0.3`; other target shapes; the exact `F₁, F₂` projector weights (g and PP span them).
- The limit `ε → 0` under the outer integral, by an explicit majorant; `ξ → 0`, where the gap closes (for the vertex graph `ξ ≥ x`).
