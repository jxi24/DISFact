# Is the order g_s² remainder of each graph suppressed for the whole H3 class? (#387, part A)

Marks: [L] read in the Lean source, [P] paper argument, [N] numerical. Nothing is proved in Lean; no Lean file changed. Two-quark amplitude only
(quark leg left, antiquark leg right). Cat's ears: see `NOTES/generic-targets.md`. All numbers are for a paper model, not for the Lean evaluator.

## Results
1. **Strictly, for every T allowed by H3: no** [P, N]. H3 `holder` puts no bound on how fast its constant `C(δ)` grows for `ξ → 1`. If it grows like `exp(1/(1−ξ))` or faster,
   the ladder remainder has no limit `ε → 0`, at any `Q` (section 5). By the same argument the ladder PDF of that target has no Laurent expansion at `ε = 0`, so H1 should exclude it [P].
   It is also excluded by a mass gap, or by `C(δ) ≤ C δ^(−M)`, the form that `gluon_zero` (2) already has [L].
2. **For targets whose `C(δ)` grows at most like a power: yes for all three graphs** [P, N]. The remainder is finite and falls like `(m/Q)^p log^N` with
   **`p = 2 min(α, 1)` for struck line and vertex, `p = 2` for the ladder**; `α` = exponent of `holder`. So `p > 0` for each target, but there is no common `p` for the class.
3. The worst large-`ξ` and small-`ξ` targets inside `decay` change only the size, not the power: `Q⁻²` times logs. Near `N₀ = 3/2` the large-`ξ` tail gives `p = 4N₀ − 4 > 2`.
   For `N₀ < 3/2` it would limit the power (seen, section 4). The small-`ξ` exponent does not enter, because `ξ ≥ x_N` in these graphs.
4. `F₁` and `F₂`, `x = 0.05, 0.3, 0.7`, leading, small and `k_T` spin components: same behaviour. Gap in the check: the vertex graph, target `edge`, leading component, is not resolved at `Q = 256`.

## Model
`P⁺ = m = μ = 1`, Feynman gauge, `T = φ(ξ, u, t) τ̸`, `u = −k²`, `t = k_T²`; `τ = (1,0,0)` lead, `(0,1,0)` small, `(0,0,k_T)`. Small and `k_T` are not 0 at `k⁻ = 0`.
Exact graphs: `x_N`, massive `P`, `photonSplit` at `d = 4`. Region terms: `x`, massless `P` [L]. Values are divided by the tree value `weight · f(x)`; factors `g²`, `C_F`, `π` dropped, a different constant for each graph.

| target | φ | tests |
|---|---|---|
| smooth | `ξ(1−ξ)³ u e^(−u−t)` | reference |
| gap | `ξ^(−0.9) w/(1+w) e^(−w−t) (1+u+t)^(−3.1)`, `w = (1−ξ)u − ξ² − t ≥ 0` | mass gap, `f ~ (1−ξ)^2.1`, small-`ξ` exponent `e = 0.55` |
| edge | `ξ^(−0.9) u/(1+u) (1+u+t)^(−3.1) exp(−(1−ξ) ln²(1+u+t))` | no gap, `f(1) ≠ 0`, pure power tail at `ξ = 1`; `N₀ = 1.55`, `e = 0.55` |
| cusp, cusp5 | `smooth · (1 + |ξ−x|^α)`, `α = 1/4`, `1/2` | only Hölder continuous at the measured `x` |

I checked these against the clauses of H3 on paper only [P]: `decay` (1) holds because the last factors fall faster than any power at fixed `1−ξ`.

## 1. Ladder [N] (`scripts/generic_class_ladder.py target x`, 1–10 s)
One cut (quark + gluon). `E − T_{T} − U_{T,x,y}` at the same `(ξ, u, t)`. `F₁`, `x = 0.3`; last column: power between the last two `Q`:

| target, comp. | Q = 4 | 16 | 64 | 256 | power |
|---|---|---|---|---|---|
| smooth lead | −1.36e-1 | −1.37e-2 | −1.13e-3 | −8.73e-5 | 1.85 |
| gap lead | −1.05e-2 | 1.13e-3 | 1.92e-4 | 1.97e-5 | 1.64 (1.76 at 1024) |
| edge lead | −7.97e-2 | −6.66e-3 | −4.56e-4 | −3.00e-5 | 1.96 |
| cusp lead | −1.76e-1 | −1.58e-2 | −1.25e-3 | −9.61e-5 | 1.85 |
| edge small | −6.6e-3 | −4.2e-4 | −2.4e-5 | −1.4e-6 | 2.07 |
| edge k_T | 3.2e-2 | 4.5e-3 | 4.2e-4 | 3.5e-5 | 1.80 |

- `Q²·remainder` is about `a + b ln Q`. Low local powers (gap: 1.3–1.4 for `F₂`, 1.3 for `F₁`) come from a sign change of this form, not from a smaller power.
- **New against the vertex graph:** small and `k_T` components contribute at leading power, through the gluon-in-PDF region: `2x²/M` and `−2xzt/M`, `M = z(1−z)u`, `z = x/ξ`. The region term removes them.
- Controls: without `T` the lead part grows (smooth 0.39, 0.79, 1.09, 1.37). Without `U` constants stay: 0.34 lead, 0.105 small, −0.25 `k_T` (smooth); 0.68, 0.37, −0.53 (edge).
- Error: change from `n = 5` to 7 nodes: at most 1e-6 absolute at `Q = 256`; gap 2 %, others below 1 %.

## 2. Struck line [N] (`scripts/generic_class_struck.py target x`, 1 s)
Cut through the loop (a plus distribution in `K²`), cuts beside it (scaleless, 0), UV value, minus the same for `T_{T}`. `F₁`, `x = 0.3`:

| target, comp. | Q = 4 | 16 | 64 | 256 | power |
|---|---|---|---|---|---|
| smooth lead | −1.38e-1 | −2.1e-2 | −2.1e-3 | −1.8e-4 | 1.77 |
| gap lead | −7.95e-2 | −1.07e-2 | −1.03e-3 | −8.65e-5 | 1.78 |
| edge lead | −2.8e-2 | −1.0e-2 | −1.16e-3 | −1.06e-4 | 1.73 |
| edge small | 3.6e-2 | 6.2e-3 | 6.3e-4 | 5.5e-5 | 1.76 |
| edge k_T | −4.9e-2 | −7.7e-3 | −7.7e-4 | −6.6e-5 | 1.77 |
| **cusp lead** (`α = 1/4`) | −1.83 | −8.2e-1 | −3.9e-1 | −1.9e-1 | **0.52** |

- The cusp gives `2α = 0.5`. The tree graph has the same power (tree remainder 0.155, 0.080, 0.040), so this is not a one-loop effect.
- Controls: without the region term the value grows like `2 ln Q` (3.5, 6.3, 9.1). Without the UV value in the exact graph a pole `1.000/ε` stays.
- `x = 0.05`, `0.7` (ladder and struck line, gap and edge): last powers mostly 1.5–1.9 up to `Q = 256` (`x = 0.7`, gap also 1024); outliers (0.85 to 2.7) are leading or small entries near a sign change.
- Error: `n = 5` against 8: below 0.5 % at `Q ≥ 16`.

## 3. Vertex graph with the worst targets [N] (`scripts/generic_class_vertex.py target x`, 20–100 s)
`F₁`, `x = 0.3`, leading component:

| target | Q = 16 | 64 | 256 | 1024 | power | without R2 |
|---|---|---|---|---|---|---|
| smooth | 9.50e-2 | 8.32e-3 | 6.67e-4 | | 1.82 | 0.21 |
| gap | 4.78e-2 | 4.22e-3 | 3.41e-4 | 2.68e-5 | 1.84 | −0.73 |
| gap, `x = 0.7` | −1.33e-1 | −1.28e-2 | −1.07e-3 | −8.2e-5 | 1.85 | 2.18 |
| gap, `x = 0.05` | 4.79e-2 | 4.24e-3 | 3.7e-4 | 6e-5 (error 3e-5) | 1.76 | −0.60 |
| edge | 8.0e-2 | 7.4(5)e-3 | 4e-4 to 1e-3 | | 1.7 (16 → 64) | −0.75 |
| **cusp5** (`α = 1/2`) | −1.49 | −0.88 | −0.40 | −0.16 | 0.57, 0.66 | |

- cusp5: `Q·|value|` = 23.8, 56.3, 102, 162–166 (`n = 5`, 4): second differences are nearly constant, so `Q⁻¹ ln²Q`, i.e. `p = 2α` with two logs.
- Small and `k_T` components: powers 1.7–2.1 at `Q = 256` for smooth, gap and edge at all three `x`; one entry (edge, `F₂`, `k_T`, `x = 0.7`) changes sign and shows no clean power.
- **Error.** Region poles cancel to 1e-9 or better (4e-7 for cusp5). Smooth and gap: 3e-7 to 3e-5 absolute. Edge: the lead value moves by 7e-4 between `n = 4, 6, 8` at `Q = 256` (1e-3 at `x = 0.7`),
  so there only a bound of about 1e-3 against `E = −21` is shown.
- **A false alarm.** A first run (gap, `x = 0.7`) went to a constant −1.6e-3. Cause: my `k⁻` grid ended at −43, too short for `ξ` near 1. With the grid to −1e5 the power is 1.85.

## 4. Power counting [P]; which clause gives which power
Exact minus region at the same `(k⁻, k_T)`: relative corrections `(u + t + m²)/Q²`, and a shift of the measured fraction, `ξ_v − x = O((t + m²)/Q²)`.

| Region of the integral | Clause | Power |
|---|---|---|
| `u, t ~ m²`, interior: expansion of the kernels | `decay`, finite first moment | 2, logs |
| same, shift of `ξ` under the plus distribution in `K²` (tree, struck, vertex) | `holder` | `2α`, logs |
| ladder: no `δ(K²)`, `ξ` is integrated, so the shift does not matter | — | 2 |
| `u, t ~ Q²`, only near `ξ = 1`: `∫dk⁻d²k_T (u+t)^(−2N₀)` | `decay` (2) | `4N₀ − 4 > 2` |
| `k² → 0` in the ladder, kernel `1/\|k²\|` | `spacelike` + `holder`: `φ ≤ C(δ)\|k²\|^α` | integral ~ `ln C(δ)`; section 5 |
| `k² → 0` in vertex and struck line, kernel at most `ln \|k²\|` [N] | `decay` | no loss |
| `ξ → 0` | not reached, `ξ ≥ x_N` | — |

- Why `N₀ > 3/2`: the first moment `∫dk⁻d²k_T (u+t)(1+u+t)^(−2N₀)` converges only for `2N₀ > 3`. Check [N], target `edge` with smaller `N₀`, ladder lead at `Q = 256`: power 0.56 for `N₀ = 1.1` (predicted 0.4),
  1.08 for 1.25 (predicted 1.0), 1.96 for 1.55. So the bound in H3 is the right one for `p = 2`.
- A transverse `τ_T(k)` counts only through its part along `k_T`; the other part is odd under reflection and drops out. So the `k_T` row covers it.

## 5. The counterexample to "every T in H3" (`scripts/generic_class_edgeholder.py`, 2 s)
`φ = min(1, u e^((1−ξ)^(−a))) e^(−u−t)` for `0 < ξ ≤ 1`, `u > 0`, any τ, `a ≥ 1`; 0 for all other leg lists.
- **H3 allows it** [P, clauses read in L]: `φ ≤ e^(−u−t)` gives `decay`; it is 0 for `k² ≥ 0`, so `spacelike` holds and there is no jump; at margin `δ` it is Lipschitz with `C(δ) ~ e^(δ^(−a))`, and `holder` allows any
  `C(δ)`. `gluon_zero` asks for a nonempty set of gluon legs, so it says nothing here.
- **The graph and the PDF region both contain `1/|k²|`** [N]. `∫du/u min(1, C u) e^(−u) ≈ ln C = (1−ξ)^(−a)`, not integrable up to `ξ = 1`. The `U` term cut at `1−ξ = 1e-1 … 1e-4`: 4.0, 5.2, 6.3, 7.4 (`a = 1`),
  12, 57, 485, 4729 (`a = 2`), but 2.7, 2.9, 3.0, 3.0 for `a = 1/2`.
- **It does not cancel in the remainder** [N]. The coefficient of `1/|k²|` in `E − T − U` at `ξ → 1` is `0.136/Q²` (lead), `0.108/Q²` (small), `−0.271/Q²` (`k_T`), stable for `Q = 16, 64, 256`. So the remainder is
  power suppressed in size but infinite: like `ln|ε|` for `a = 1`, `|ε|^(1/a−1)` for `a > 1`, as `ε → 0⁻`.
- In the evaluator such a term is not meromorphic at `ε = 0`, so its value would be the junk value 0 while the pole of `T_{T}` stays. No limit either way [P].
- The same mechanism could act on the plus distributions of struck line and vertex for amplitudes built for one sequence of `Q` values. Not tested [P].

**PROPOSAL (project lead decides).** Either (a) keep H3 and state the theorem with H1, whose `pdf_finite` should exclude such targets (to be proved), or (b) recommended for a clean class: in `holder` replace the constant `C(δ, N)`
by `C(N) δ^(−M)`. Then `ln C(δ) ~ M ln(1/δ)` is integrable and the counterexample is gone. The targets of the table above with `u/(1+u)` or a gap satisfy this for a suitable `M` [P].

## Not checked
- The Lean evaluator; H3 and H1 for the targets, in Lean. That H1 excludes the target of section 5 is an argument, not a proof.
- `γ^μ γ₅` components of `T` (they could enter only through the `P^μP^ν` mode); colour non-singlet parts; gluon legs of the target; gauge parameter other than 1; antiquark flow, taken as the mirror image.
- Whether Lean multiplies the UV value with the `d`- or the 4-dimensional photon weight; assumed `d`. The difference is a constant times the tree remainder, so also suppressed.
- Majorants for `ε → 0` under the outer integrals; `Q → ∞` uniformly in `x`; `x` close to 0 or 1.
- Values of `α`, `N₀`, `e` other than those listed; combinations of a cusp with a power tail.
