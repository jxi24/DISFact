# R2: the `η → 0⁺` limit of k = 2 dim-reg values (Wilson-line loop gluon)

**Summary**
1. The problem is real. Each PDF Wilson graph with a loop gluon goes like `η^{−ε}`: the limit exists only for `Re ε < 0`.
2. The singular point is `l⁺ = 0`, an endpoint of the interval `[0, k⁺]` of [GE.E29d]. For `Re ε < 0` the limit is `Γ(ε) B(−ε, 2−ε) (−k²)^{−ε}`, no `iπ` term.
3. For `Re ε > 0`, `limUnder` returns a fixed unspecified constant. `𝓝[≠] 0` contains both signs.
4. The DIS term `T_{T,x}` has the same behaviour, not a meromorphic value: `1/(n·l)` cancels, and the pole is the struck line's, with `iη`.
5. For `Re ε < 0` the two virtual sides have the same limit. For `Re ε > 0` neither side has one, and the growth coefficients differ.
6. Exact DIS cuts and `T_{T}` terms with a massless on-shell line have the same disease, without any Wilson line.
7. Summing real and virtual cuts before the limit does not cure it for `Re ε > 0`: uncut gluons have `l² = −iη`, cut ones `l² = 0`.
8. At `Re ε < 0` the sum converges pointwise in `ξ`; the smooth target is the test function. `CoeffFn` values are not needed.
9. Second defect, found on the way: the real PDF graphs (Wilson and rung) evaluate to 0 for every `ε`, by routing and breakpoints.
10. `pdf_finite` at `k = 2` is not usable as it stands, and looks false for a generic quark target (paper argument).
11. `k = 0, 1` are unaffected: tree shape, no `l_T` integral.
12. Recommendation: (E), the limit for `Re ε < 0` continued in `ε` near 0, and a separate fix of defect 2. Blocker: B102.

Labels: **[S]** `scripts/r2_rapidity_check.py`; **[D]** read off the definitions; **[P]** paper argument, not in Lean.

## 1. Order of operations [D]

`termEvalDBare` [GE.15d], shape `.one j c`: `lim_{η→0⁺} ∫ db ∑_{intervals} endpointDR (l_T-integral at finite η)`. So at finite `η`:
`l⁻` (residues), `l_T` (`D.integral (2−2ε) 2`), `l⁺` (`endpointDR` between breakpoints), blob variables `b` (Lebesgue), then `η → 0⁺`, per term.
`endpointDR` continues only a power singularity already present at fixed `η`. At `η > 0` there is none at `l⁺ = 0`.

## 2. PDF graphs, one quark leg pair, `V = −k² > 0`, `y = l⁺/k⁺`

After the residue at `l² = −iη` [S, identity to 4e-15]: `−y((k−l)² + iη) = (l_T − y k_T)² + y(1−y)V − iη`. The numerator is `n̸(k̸−l̸)n̸ = 2(k−l)⁺ n̸`. Up to common factors:

| Graph | value at finite `η` |
|---|---|
| virtual, left | `−F(ξ) Γ(ε) ∫₀¹ dy (1−y) [y(1−y)V − iη]^{−ε} / (y − iη/k⁺)` |
| virtual, right | complex-conjugate prescription |
| real, Wilson vertex right | `+Γ(ε) ∫ dk⁺/k⁺ F(k⁺)(1−y) [y(1−y)V − iηy]^{−ε} / (y − iη/k⁺)`, `y = 1 − ξ/k⁺` (intended graph, see section 5) |
| real, Wilson vertex left | complex-conjugate prescription |
| rung | no `1/y`; `Γ(ε) y^{−ε}` is integrable |

`F(k⁺)` is the blob integrated over `k⁻, k_T`. The region `y ∼ η` contributes `c(ε) η^{−ε}`, for example `c = (−i)^{−ε}/ε` at `V = k⁺ = 1`.

| | `Re ε < 0` | `Re ε = 0`, `ε ≠ 0` | `Re ε > 0` |
|---|---|---|---|
| virtual, each side | `Γ(ε)B(−ε,2−ε)V^{−ε}` | bounded oscillation, no limit | diverges as `η^{−Re ε}` |
| real, each side | converges | no limit | diverges as `η^{−Re ε}` |
| rung | converges | converges | converges |

[S] `(I − I₀) η^ε` is constant to the printed 4 decimals between `η = 1e-12` and `1e-16`, for seven `ε`. At `ε = 0.1` the error grows 24, 62, 155, 389 for
`η = 1e-4 … 1e-16`; at `ε = −0.2` it falls 0.85, 0.13, 0.021, 0.0034. Left + right does not cancel it.
Imaginary part [P]: `iπδ(l⁺)` multiplies `(l⁺)^{−ε}`, which is 0 at `l⁺ = 0` for `Re ε < 0`. So there is none, per graph. At `ε = 0` there would be one.

Junk value [P]: where no limit exists, `limUnder` is `Classical.epsilon` of an everywhere false predicate, one fixed unknown complex number.

## 3. DIS terms

- **`T_{T,x}`, virtual.** The K numerator gives `l⁺γ⁻/(n·l) = γ⁻`, so nothing singular is left of `1/(n·l)`. The struck line is
  `(P̂−l̂)² + iη = −2q⁻l⁺ + iη`. This is the PDF integrand with the eikonal `iη` replaced by `iη/(2q⁻)`. [S] Same limit `I₀` for `Re ε < 0`,
  same `η^{−ε}` growth with another coefficient for `Re ε > 0`. The hard factor equals vertex × Wilson propagator to 4e-16 (`b94_eikonal_momentum.py`).
- `l⁺ = 0` is a breakpoint (gluon line), but at finite `η` it is not an endpoint power. `endpointDR` does nothing there.
- **`T_{T,x}`, real.** Same integrand as the real PDF graph, with `iη/(2q⁻)` [P].
- **`T_{T}T_{T,x}`** [P]: `k̂² = 0`, so the mass term is `−iη` alone: `(−iη)^{−ε}` times a logarithm. Limit 0 for `Re ε < 0`, none for `Re ε > 0`.
  The partonic side sets this scaleless value to 0, which is the continued value.
- **Exact virtual vertex.** `P² = 0` by the cut `δ⁺`: `Δ = x(1−x)A − iη`, `∫Δ^{−1−ε}` has the final-state collinear pole. [S, scalar integral]
  error 25, 63, 158, 398 at `ε = 0.1`; converges at `ε = −0.2`.
- **Exact real interference.** `1/(P² − iη)` at `P² → 0`: `π/sin(πε) · ((−iη)^{−ε} − 1)`. [S, scalar integral] Same behaviour.
- **`T_{T}` vertex.** Both kinds of pole; growth `η^{−ε} log η` [S, scalar integral].
- Scalar integrals: that the numerators do not remove the poles is [P] (Feynman-gauge collinear poles of single graphs).
- **Exact rung**: no such pole; the limit exists.

## 4. Does the k = 2 match hold?

- `Re ε < 0`, virtual cuts: yes, graph by graph, as limits. The common value is meromorphic near 0.
- `Re ε > 0`: no. DIS gives junk × coupling factor; the PDF side gives weight × Born × junk.
- PDF side continued without `iη`, DIS left as it is: agrees for `Re ε < 0` only.
- Target gluons (`k = 1`, tree shape): `∫ dg F(g)/(±g + iη)` with `F` Hölder at `g = 0` ([H3] `holder_gluon`, B82). No `ε`-dependent power, so the
  limit exists for all `ε`. The DIS pole is again the struck line's `iη/(2q⁻)`, and the `iπδ` terms agree. Nothing changes.

## 5. Real PDF graphs evaluate to 0 (defect 2) [D], [S]

The script transliterates [GE.7], [GE.E27d], [GE.E27g], [GE.E29b] and runs all 120 vertex labellings with random half-edge labels.

| Graph | target is vertex 0 (24) | target is another vertex (96) |
|---|---|---|
| virtual Wilson | `.one` | `.one` |
| real Wilson | 14 `.one` with support outside the breakpoints, 10 `.other` | `.other` |
| rung | 15 `.one` with support outside the breakpoints, 9 `.other` | `.other` |
| DIS vertex, interference, rung | in range | in range |

- `.other` is 0 by definition. It arises because a target leg is a loop coordinate, and the only free direction is the pinned cut Wilson line.
- `.one` case: the loops are `p` (pinned, `ξP⁺`) and `l`; every line carrying `l` has its zero at `l⁺ = 0` or at `k⁺ = ξP⁺ + l⁺ = 0`.
  The interval between them has `l⁺ < 0` (physical orientation), where the cut `θ(l⁺)` is 0. The support `0 < l⁺ < (1−ξ)P⁺` lies beyond the last breakpoint.
- In that routing `l_T` would also be integrated at fixed `p_T`, not at fixed `k_T`; [P] the outer `p_T` integral then diverges for `Re ε < 0`.
- Natural form of a fix: `k` and `l` as variables, `δ(k⁺ − l⁺ − ξP⁺)` fixing `l⁺`, `k⁺` a blob variable. No `endpointDR` is then needed.

## 6. Sum over cuts, `pdfBare`, `FiniteFor`

[S] With the intended real graph and a smooth `F`, at `ξ = 0.35`: real + virtual converges for `Re ε < 0` to
`Γ(ε)V^{−ε} ∫ dy y^{−1−ε}(1−y)^{1−ε} [F(ξ/(1−y))/(1−y) − F(ξ)]`, finite apart from the UV pole `Γ(ε)`. This is Collins (9.16) with `F` as test function.
For `Re ε > 0` the difference still grows as `η^{−ε}` (0.14, 0.35, 0.88, 2.2 at `ε = 0.1`). Giving the cut gluon the virtual mass term `−iη` makes
it converge (5.6e-3 … 1.6e-13), so the cause is the mismatch `l² = 0` against `l² = −iη`.

As the definitions stand, at `k = 2` for a quark target: real graphs 0, virtual graphs junk for `Re ε > 0`, double pole for `Re ε < 0`.
[P] `pdf_finite` then looks false: the other graphs and `Z¹ ⊗ f⁰` are taken meromorphic near 0 at fixed `ξ` (assumed, not proved). A finite limit from `Re ε > 0`
makes their sum regular, and the virtual double pole is left at `Re ε < 0`. `Z¹` cannot repair this, as it is one Laurent polynomial for both signs.
`dis_finite` and H5 `dimReg` use the same per-term limits; whether they fail was not worked out.

## 7. Options

Runs are agent runs of about 60 tool calls, a rough judgement by comparison with `design-p4-k2.md`. Defect 2 costs 2–4 runs more in every option.

| Option | old → new | Cures | Statement text changed | Runs |
|---|---|---|---|---|
| (A) limit after summing cuts | `pdfBare = ∑ lim_η` → `lim_η ∑` | nothing at `Re ε > 0` as the evaluator stands; needs `−iη` in cut lines too. `T_{T}` keeps its initial-state collinear `η^{−ε}` [P] | none, but [H2.d2], [H2.d3], [P4.d*] change | 5–8, incomplete |
| (B) drop `iη` in loop-gluon Wilson lines | `±i/(p⁺ ± iη)` → `±i/p⁺` | Wilson pole only; gluon and quark lines keep `iη`; DIS struck lines not cured | none | 2–3, incomplete |
| (C) `CoeffFn`-valued PDFs | `pdfBare : ℂ → ℝ → ℂ` → `ℂ → CoeffFn` | not the `η` problem; not needed for a smooth target | H2, [P4], main theorem | 10+ |
| (D) one-sided `ε` | `𝓝[≠] 0` → `𝓝[{ε | Re ε < 0}] 0` | all graphs of sections 2, 3 | `FiniteFor` (H1), H5 `dimReg`, [P4], [R.15], coefficient limits | 4–7 |
| (E) continuation in `ε` | `.one` branch of [GE.15d]: `lim_η v(η, ε)` → the function meromorphic on a ball around 0 that equals `lim_η v(η, ε)` for `Re ε < 0` (0 if none) | all graphs of sections 2, 3 | none; an approved definition changes | 5–9 |

- All options leave `k = 0, 1` (tree branch) alone, so P4.h8.s3 can go on. (D) would still touch its `𝓝[≠]` statements (26 files use the filter).
- (E): `merContinuation` [P0.d20] asks for meromorphy on all of `ℂ`. For a Hölder `F` the real graph continues only to `Re ε <` the Hölder exponent, so a local version is needed.
- (E) at `k = 2`: P4.h12 and h13 compare limits at `Re ε < 0` and use the identity theorem. New work: meromorphy of each graph value near 0.
- (E) and Collins: infrared poles are regulated at `Re ε < 0` and continued, as in ordinary dimensional regularization. Rapidity poles become
  extra `1/ε` poles per graph that cancel between cuts; in Collins they stay unregulated per graph and cancel in the same sum.
- #167 / E.h2: its order-two `dimReg` lemmas ask for per-term `η` limits on `𝓝[≠] 0` (`DimRegTermLimit.lean`). With (E) they need the continued value;
  with (D) the filter changes. Which of its proved lemmas survive was not checked.

**Recommendation:** (E), then defect 2. (D) is the fallback if meromorphy per graph is too costly.

## 8. Not checked

Numerators of the exact DIS cuts beyond the scalar integrals; `k² > 0` targets (threshold singularities at interior `l⁺`); the cancellation of the
`η^{−ε}` terms in `dis_finite`; leg self-energies (off shell, expected harmless); antiquark operator (same by conjugation); the Lean proofs of all [P] items.
