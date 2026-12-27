# Study: gluon channel at order g_s² (k = 2), paper derivations and numerical checks (2026-12-27)

Companion of `NOTES/study-gluon-code.md` (Lean side; its issues are cited as code-I1 … I10). No Lean change, nothing here is proved in Lean.
Marks: **[P]** paper, **[N]** numerical, **[?]** open. Scripts (`python3 -I`, numpy): `gluon_fusion_lib.py` (engine), `gluon_ward_check.py` (15 s),
`gluon_region_check.py` (30 s), `gluon_end_to_end.py` (70 s).

## 0. Result
- **No show-stopper in the physics.** Leading-twist factorization of the gluon channel holds for the *sum* of the four fusion graphs and an *arbitrary* target tensor `M^{μν}(k)`. The Ward identity needed is that of the hard quark loop, exact off shell. `k_μ M^{μν} = 0` is not needed for it. [P, N]
- **It fails graph by graph** as soon as `M^{+ν} ≠ 0`: single graphs grow like `Q²/m²`. H5 is stated per forward graph, so today it excludes such targets. [P, N]
- After the exact rewriting `M → M̃` (section 2) the simple approximators suffice: one transverse projection, no K gluon, only `{T}` and `{T,x,y}`, no Wilson-line graph. [P, N]
- For a target allowed to reach `k² = 0`, the exact graph and the PDF have a logarithmic divergence `∫dV/V` unless `k_μ k_ν M^{μν} → 0` there. This is a separate gap in H3. [P, N]

## 1. Notation and graphs
- `k` target gluon, `k⁺ = ξP⁺`, `V = −k² ≥ 0`, `z = x/ξ`, `y = 1 − z`. Final state quark `p₁`, antiquark `p₂`. `r₁ = k − p₂ = p₁ − q`, `r₂ = p₁ − k = q − p₂`. `a_s = (g_s/4π)²`, `S_ε = (4π)^ε/Γ(1−ε)`, `T_F = ½`, `d = 4 − 2ε`, charge² = 1.
- `M^{μν}(k)`: contravariant, colour-summed (`Σ_a M^{aa}`), full gluon propagators included, `μ` left, `ν` right. Measure `d⁴k/(2π)⁴`.
- **Amplitudes** [P]: `A₁^{αμ} = γ^α r̸₁ γ^μ / r₁²`, `A₂^{αμ} = γ^μ r̸₂ γ^α / r₂²`, between `ū(p₁)` and `v(p₂)`.
- **Four cut graphs per flavour**: `11*`, `22*` (ladders: struck quark, struck antiquark), `12*`, `21*` (crossed, "box"). Reversing the flow exchanges `11* ↔ 22*` and `12* ↔ 21*`. [P]

| Factor | Value | Mark |
|---|---|---|
| colour | `tr(tᵃtᵇ) = T_F δᵃᵇ` in every graph: `T_F Σ_a M^{aa}`, no `1/8` (the `1/8` belongs to the partonic average) | [P] |
| sign | `+1`: loop sign `−1` times the sign of the cut antiquark, `Σ v v̄ = p̸₂` | [P] |
| symmetry | none: the two gluon legs are on different sides, `q` and `q̄` are distinct, full phase space for each graph | [P] |
| `ggg`, ghosts | absent at this order | [P] |

- **Exact value** [P], `ab` = `photonSplit` [GE.E23b]:

      h_i(k) = ½ S_ε μ^{2ε} s^{−ε} T_F ∫₀¹ dy' [y'(1−y')]^{−ε} ⟨ −ab₁ g_{αβ}T^{αβ} + ab₂ P_αP_β T^{αβ} ⟩,   F_i = ∫ d⁴k/(2π)⁴ θ(s) h_i(k),
      T^{αβ} = Σ_{a,b} tr[p̸₁ A_a^{αμ} p̸₂ Ā_b^{βν}] M_{μν},   s = (k+q)²,   ⟨·⟩ = average over S^{d−3}.

  The factor `½` is `(1/4π)(4π)²(1/8π)`.

## 2. Ward identities and the `A⁺A⁺` terms
**Per graph and in the sum** [P]. With `p̸₂ v = 0`, `ū p̸₁ = 0`:

    k_μ ū A₁^{αμ} v = ū γ^α r̸₁r̸₁ v / r₁² = + ū γ^α v,      k_μ ū A₂^{αμ} v = − ū γ^α v,      sum 0.

- Exact for every `k²`, every `k_T`, in every `d`, on either side of the cut, before the phase-space integral. Colour is the same in both terms, so nothing non-abelian enters.
- The cancelling pairs are `{11*, 21*}`, `{12*, 22*}` for the left gluon and `{11*, 12*}`, `{21*, 22*}` for the right one. One graph alone leaves the contact term `±ūγ^αv`. [N]: `|A₁+A₂|/|A₁| = 1.5e−14` at `k² = −1.15`, extra-dimensional component included.
- **At finite η** [P]: `r²/(r² + iη)` replaces `1`, so the identity fails by `iη/(r² + iη)`. In Lean it holds only after `η → 0`. For `V > 0`, `r₁² ≤ −zV`-type bounds hold on both quark lines, so the limit is dominated.

**The exact rewriting** [P]. Write `M^{μν} = (k^μ/k⁺)M^{+ν} + (rest without a + component)`, on both sides. The `k` terms vanish in the sum:

    Σ_graphs H·M = Σ_graphs H·M̃,
    M̃^{μν} = M^{μν} − k^μ M^{+ν}/k⁺ − M^{μ+} k^ν/k⁺ + k^μk^ν M^{++}/(k⁺)²,      M̃^{+ν} = M̃^{ν+} = 0,
    (k⁺)² M̃^{ij} = ⟨(k⁺A^i − k^iA⁺)(k⁺A^j − k^jA⁺)⟩ = ⟨G^{+i}G^{+j}⟩ (linear part).

So the field strength comes out for **any** `M`. Target transversality is neither used nor sufficient to avoid the large terms: a transverse `M` still has `M^{++} ≠ 0`.

**Sizes** [P]: the component of `H` that multiplies `M^{++}` is `~ Q²/(k⁺)²` per graph, against `H_{ii} ~ 1`. **[N]** at `ε = 0`, `x = .2`, `ξ = .5`, `k_T = (.4,−.3)`, `F₁`:

| Target | Q² | 11* | 12* | sum | sum with `M̃` |
|---|---|---|---|---|---|
| only `M^{++} = 1` | 10² | 360.86 | −358.92 | 3.872462 | 3.872462 |
| | 10⁴ | 36656 | −36653 | 6.265873 | 6.265873 |
| arbitrary positive | 10⁴ | 72529 | −72522 | 12.452305 | 12.452305 |
| same, projected to `k_μM^{μν} = 0` | 10⁴ | 16896 | −16890 | 12.452305 | 12.452305 |

- Slopes in `Q²`: graphs 1.00, sums 0.08 to 0.11 (the logarithm). `F₂` behaves the same.
- The last two rows agree because subtracting `k^μ(…)` does not change `M̃` (checked to 4e−16).
- `M^{++}` alone gives a leading contribution: `M̃^{jj} = k_T²M^{++}/(k⁺)²`. Cancelling only the large part and dropping the rest is wrong.

**Answer to the show-stopper question.** For an arbitrary amplitude with the H3 bounds, factorization holds graph-sum-wise and needs no new hypothesis on the polarization. What does not hold is any bound per graph or per forward graph (H4/H5 as written): the four cuts lie in different forward graphs. A new clause is needed only for `k² → 0`, next.

**`k² → 0`** [P]. At `κ = 0`, `V → 0` the ladder numerator is `∝ k_μk_νM^{μν}` (from `k̸γ^μk̸ = 2k^μk̸`), against `1/(κ² + yzV)²`. Renormalized quark PDF at fixed `k`:

    φ_q(k) → 8 T_F y z · k_μk_νM^{μν}/V + O(log V),      so ∫dV φ_q diverges logarithmically if k·M·k ≠ 0 at V = 0.

- [N] (`8T_F y z kMk` against `V φ`): `V = 10⁻³`: .1193, .1218; `10⁻⁴`: .1199, .1202. For a current with `k·J = 0`: `Vφ` = 1.1e−3, 1.5e−4 → 0.
- `M̃` does not help: `k·M̃·k = k·M·k` at `k² = 0`.
- It occurs in the exact graph as well, so H5 `integrable` fails for such targets. It is the gluon version of the limit recorded for quarks in H5 (`γ⁻` component at `k⁻ = 0`, B103): there the numerator is `∝ tr[p̸Φ]`. [P]
- A stable target has no such point: `V ≥ ξ²M²/(1−ξ) > 0` (the formula in the H3 docstring).

## 3. Regions and approximators
Leading regions of the graph sum [P]:

| Region | Graphs | Meaning | With `M̃` |
|---|---|---|---|
| `{T}` | all four | hard fusion | needed |
| `{T,x,y}` | `11*` (and mirror in `22*`) | collinear spectator, both gluons on the quark line | needed |
| `{T,x}`, `{T,y}` | `12*`, `21*` | spectator crosses the cut between `A` and `H`, other gluon is a K gluon | 0 |
| spectator collinear, both gluons K | `22*` | spectator joins two hard vertices | 0 |

The last two rows are leading when `M^{+ν} ≠ 0`. [RG.5] excludes `{T,x}`, `{T,y}` by `attach_not_cut`, and cannot describe the last one by vertices.

**Region terms**, pointwise in `k` [P]:

    {T}:       w_i · M̃^{jj}(k) · C_i(x/ξ, ε),        w = 1 (F₁), x (F₂)
    {T,x,y}:   w_i · (½ or 1) · [φ_q(k) + φ_q̄(k)],   φ_q̄ = φ_q for every M
    T_{T}T_{T,x,y}: massless on-shell k, ∫dκ² κ^{−2ε}/κ² = 0 in dim reg.

- Signs: region terms add with `+`; the nested one is subtracted, value 0, but its **integrand** is needed in the 4-d remainder.
- **Gluon projection** [P]: `k → k̂ = (k⁺,0,0_T)`, `M → M̃^{ij}` with `i, j` transverse. After the phase-space integral rotation invariance gives `H^{ij} = δ^{ij} H^{ll}/(d−2)`. So `1/(2−2ε)` is a *result* of the integral and need not be put in the approximator. No rotation invariance of the target is needed. [N]: a pair `diag(1,−1)` at `k_T = 0` integrates to `−3e−16`. Pointwise in `l_T` the averaged projection is not accurate (agrees with code-I4).
- Sign (agrees with code-I1): an isotropic pair `aδ^{ij}` with `a > 0` contributes `+a Σ H^{ii}`.

**Numerical check** [N], `D = exact − {T} − {T,x,y}` at fixed `k`, `x = .2`, `ξ = .5`. The predicted form is `Q²D = A(Q²)^{−ε} + B`. `A, B` fitted at two values of `Q²` predict the next lower one.

| ε | Target | F | `Q²D` at 10³, 10⁴, 10⁵, 10⁶ | exact/w at 10⁶ | predicted/actual at 10³; 10⁴ |
|---|---|---|---|---|---|
| −.2 | positive | 1 | .208, .425, .772, 1.352 | 60.46 | .993; .954 |
| −.2 | positive | 2 | 13.5, 27.4, 49.4, 84.4 | 148.5 | .998; .998 |
| −.2 | non-symmetric | 1 | −.972, −1.296, −1.807, −2.598 | 38.30 | 1.001; 1.009 |
| −.2 | non-symmetric | 2 | 19.7, 40.7, 73.9, 126.7 | 93.62 | .998; .999 |
| −.35 | positive | 1 | .158, .362, .823, 1.974 | 204.7 | .989; **.851** |
| −.35 | positive | 2 | 11.2, 29.8, 71.5, 165.2 | 519.9 | .997; .994 |
| −.35 | non-symmetric | 1 | −4.25, −9.42, −20.98, −46.78 | 127.0 | 1.000; 1.004 |
| −.35 | non-symmetric | 2 | 13.7, 38.8, 95.2, 221.7 | 322.2 | .996; .997 |

- **Criteria changed during the work.** (1) First: local slope `≤ −0.9 + |ε|`. It failed on 6 of 12 lines (slopes −.55 to −.69). The prediction behind it was wrong, since `A` and `B` nearly cancel. (2) Then the fit above, within 10 %, first with Gauss nodes: all `F₁` lines failed. The causes were quadrature error and rounding in the unboosted frame; both were changed (trapezoidal rule, boost), and both `Q²` triples are printed.
- **One of 16 tests still fails** (bold). There `D` is 1e−8 of the exact value, so a constant error of order 1e−7 in `D` might explain it. A smaller step does not remove it. Cause not established [?].
- **Lead's follow-up** (same line, seven `Q²` values, 12 shifts of `Q²` by 1e−4 each, steps .25 and .2 agree): a fit of `A(Q²)^{−ε} + B` over 10³ to 10⁵ describes these points within 0.5 % and predicts 3·10⁵ within 0.7 %. Only 10⁶ is off, by 6 %, i.e. 6e−10 of the exact value; the scatter under the shifts there is 1.2 %. So the law holds over 2.5 decades and the 10⁶ point is at the limit of double precision. The step must be ≤ .25 for this (.4 is wrong by 2e−9). [N]
- Convergence of the exact value: step .3 against .4: 8e−10; .5 against .4: 7e−8; larger cutoff: 3e−13.
- **Controls, do not fall**: `M^{jj}` instead of `M̃^{jj}` in `{T}`: 25 to 207 at `Q² = 10⁶`. PDF without its Wilson-line graphs: −4.4 to −30, constant in `Q²`.

## 4. The kernel of `{T}`
Per unit `M̃^{jj}` and before the photon projection [P], traces [N] to 1e−10 at `ε = 0, −.2, .3` (first guess was too large by 2, corrected to the derived value):

    −g trace:  4[(1−ε)(1/(y'(1−y')) − 2) − 2z(1−z)/(y'(1−y')) − 2ε],     k̂k̂ trace: 4s/(1−ε).

With `B₁ = B(−ε,−ε)`, `B₂ = B(1−ε,1−ε)`, `L_ε = T_F S_ε μ^{2ε}(Q²)^{−ε}((1−z)/z)^{−ε}`:

    C₂(z,ε) = L_ε/(2−2ε) · { 4[(1−ε−2z(1−z))B₁ − 2B₂] + 16(3−2ε) z(1−z) B₂/(1−ε) }        (F₂/x)
    C₁(z,ε) = ½C₂(z,ε) − 8 L_ε z(1−z) B₂/(1−ε)                                               (F₁)

- **`C₂` is `gluonC2` [G.37.G7]–[G.37.G9] exactly**, the same formula term by term (`PartonicRealZ.lean:452–470`). There is no closed `F₁` form there; `C₁` above supplies it. Whether the evaluator `disOneLoop … .gluon` equals [G.37.G9] graph sum included was not checked here [?].
- Pole and limit [P], `P_qg = 2T_F(z² + (1−z)²)` per quark, coefficient of `a_s`:

      C₂ = −(2/ε) S_ε P_qg + C₂^{ms} + O(ε),   C₂^{ms} = 4T_F{(z²+(1−z)²) ln[Q²(1−z)/(μ²z)] + 8z(1−z) − 1}     (q + q̄ together)
      C₁ = −(1/ε) S_ε P_qg + C₁^{ms} + O(ε),   C₁^{ms} = 2T_F{(z²+(1−z)²) ln[Q²(1−z)/(μ²z)] + 4z(1−z) − 1}

  In `α_s/2π` the first is `2T_F{…}`. [N]: errors halve with `ε` (`F₂`, `z = .85`: −.0972, −.0488 at `ε = −.02, −.01`). At `F₂`, `z = .3` the linear coefficient is accidentally small (−6e−5, 7e−5), so no halving is visible.
- **`η → 0`** [P]: for `Re ε < 0` the integrand is bounded by `C[y'(1−y')]^{−1−Re ε}`, so the limit exists by domination. On `Re ε ≥ 0` it does not, at `y' = 0, 1`. The closed form continues it to `0 < |ε| < 1`.
- **`z → 1`** [P]: only `(1−z)^{−ε}` times a polynomial: integrable for `Re ε < 1`, no plus distribution, no `δ`. `ε = 0`: `ln(1−z)`. So boundedness of `f_g` near `x` is enough.
- **`z → 0`**: outside `[x, 1]`.

## 5. The quark PDF from a gluon pair
Operator at order `g_s²` [P], `p₂⁺ = k⁺ − xP⁺`, `n·v = v⁺`:

    φ_q(k) = (S_ε μ^{2ε} T_F/p₂⁺) ∫₀^∞ dκ² κ^{−2ε} ⟨½ tr[γ⁺ B^μ p̸₂ B̄^ν] M_{μν}⟩,      f_q(x) = ∫d⁴k/(2π)⁴ φ_q(k),
    B^μ = r̸₁γ^μ/r₁² − n^μ/k⁺,      r₁² = −(κ² + yzV)/y,      κ = p₂_T − y k_T.

- **Ward identity** [P]: `k_μB^μ v(p₂) = v − v = 0`. So the four graphs give `ladder(M̃)`.
- **Graphs** (`1` = quark line, `2` = Wilson line) [N], `ε = −.2`, positive `M`: `11`: 8.0749, `12`: −5.6824, `21`: −5.6824, `22`: 0, sum −3.28995641; `ladder(M̃)`: −3.28995641. With `M̃` the Wilson graphs are ≤ 4e−15.
- **The three graphs of B94 item 7**:
  - `22` is `∫d^{2−2ε}κ · 1`, scaleless, value 0 in dim reg. Its integrand is not 0.
  - `12` and `21` are **not 0 and do not cancel** each other; in this example they add. They match the missing DIS regions `{T,x}`, `{T,y}` of the crossed graphs.
  - Correction to B94 item 7: "the spectator joins two hard vertices" applies to `22` only. `12`, `21` are vertex sets, excluded by `attach_not_cut`.
- **Repairs**: `M⁺ = 0` makes all three vanish; or the rewriting `M → M̃` on both sides; or two new regions, a K gluon on them, and `G^{+j}` in the projection.
- **UV pole** [P]: `φ_q = +(S_ε/ε) P_qg(z) M̃^{jj} + finite`. The pole contains `M̃^{jj}` only; other components of `M̃` contribute to the finite part. In our convention (`Z` acts on the bare operator, like [H.P2] `expectedZ1qq`):

      Z¹_{qg}(z) = Z¹_{q̄g}(z) = −(S_ε/ε) · 2T_F (z² + (1−z)²),   a regular part only.

- **Gluon operator at order 0** [P], from Q7: `f_g(ξ) = ∫d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) k⁺ M̃^{jj}(k)` (colour-summed). Hence `∫dξ/ξ f_g(ξ) C(x/ξ) = ∫d⁴k/(2π)⁴ M̃^{jj} C(x/ξ)`: the `{T}` term is `C ⊗ f_g` with factor 1.

## 6. Small `k⁺`, `iη`, regularity
- With one gluon on each side, `k⁺` is the same on both sides, and `s ≥ 0` with `k⁻ + q⁻ > 0` forces `k⁺ ≥ x_N P⁺`. Neither `k⁺ → 0` nor `1/(k⁺ ± i0)` is reached, in DIS or in the PDF at `x`. [P] The `k⁺ = 0` questions of quark targets with K gluons (B82, B134) do not arise for the pair.
- `1/k⁺ ≤ 1/(x_N P⁺)`, so `M̃` has the decay bounds of `M` with a constant depending on `x`. **But `M̃` does not obey H3 uniformly down to `k⁺ = 0`** (two more powers of `1/k⁺`). To use `M̃` as an H3 target, multiply by a smooth cutoff that is 1 for `k⁺ ≥ xP⁺/2`; note `x_N < x`. [P]
- No pinch: `r₁², r₂² < 0` for `V > 0`. Both signs of `iη` give the same limit. [P]
- Needed of `f_g`: integrable and locally bounded on `[x, 1]` for the limit; Hölder is needed only for a rate at the threshold `ξ ≈ x + O(m²/Q²)`, where the exact phase space has a step at `ε = 0`. [P]

## 7. End to end
**Algebra** [P]: `Σ regions = C_i(ε) ⊗ f_g + c₀ f_q^{bare}`, `c₀ = 1 (F₁), 2 (F₂)` for `q + q̄`. With `f_q = f_q^{bare} + Z_{qg} ⊗ f_g`:

    Σ regions − [C_i^{ms} ⊗ f_g + c₀ f_q] = (C_i(ε) + c₀ (S_ε/ε) P_qg − C_i^{ms}) ⊗ f_g = O(ε).

**Models** [N], `x = .2`, `m = 1`, off-shellness from a spectator mass: **A** scalar target and spectator, `J = 2P − k`, `k·J = 0`; **B** two unrelated vectors plus an anisotropic diagonal part, `k_μM^{μν} ≠ 0`, not rotation invariant.

| | A, F₁ | A, F₂/x | B, F₁ | B, F₂/x |
|---|---|---|---|---|
| Σ C⊗f at `Q² = 100` | 1.67289 | 3.96246 | .34766 | .83632 |
| regions − ΣC⊗f, `ε = .1` | .441 | .970 | .081 | .182 |
| `ε = .05` | .200 | .443 | .037 | .084 |
| `ε = .025` | .096 | .212 | .018 | .040 |
| exact (`ε = 0`) − ΣC⊗f, `Q² = 10²` | 2.2e−3 | −3.2e−2 | 9.3e−4 | −6.6e−3 |
| `Q² = 10³` | 2.2e−4 | −4.7e−3 | 1.1e−4 | −9.8e−4 |
| `Q² = 10⁴` | 1.7e−5 | −6.3e−4 | 1.7e−5 | −1.3e−4 |
| slopes in `Q²` | −.99, −1.12 | −.83, −.87 | −.91, −.83 | −.83, −.89 |

Passes `≤ −0.8` everywhere (a first run with coarser nodes failed for `F₁` at 10⁴; the quadrature was refined, the criterion kept). 22 against 14 nodes in `ξ`: no change in the digits shown. Slopes above −1 are expected from `(m²/Q²) ln Q²`. The exact side was computed with `M̃`; equality with `M` is section 2.

## Issues found, by severity
1. **H4/H5 per forward graph are false for gluon pairs with `M^{+ν} ≠ 0`** (`Q²/m²` per graph). The theorem is then empty for these targets, not false. Same finding as code-I3, now with numbers. [P, N]
2. **The gluon projection uses `M^{jj}`, the operator needs `M̃^{jj}`.** For `M^{+ν} ≠ 0` this is a leading error (control: 25 of 60). [P, N]
3. **Missing regions `{T,x}`, `{T,y}`**, with nonzero PDF partners. Leading error if `M^{+ν} ≠ 0`, so [P4] would be false for such targets. [P, N]
4. **`k² → 0`**: logarithmic divergence unless `k·M·k → 0`. H3 allows it; H5 `integrable` then excludes the target. The same mechanism exists for quark pairs. [P, N for gluons; P for quarks]
5. **Pair factor**: sign (code-I1), nested term (code-I2), average (code-I4). The physics here confirms the sign and that no average is needed; the nested integrand was not tested numerically. [P]
6. **`Z_{qg}` is not pinned** by H2; the value is in section 5. Without it `coeff … .gluon` is not determined. [P]
7. **The Ward identity is exact only after `η → 0`.** Any Lean proof by `M → M̃` has to pass to the limit first. [P]
8. `F₁` has no closed gluon kernel in Lean (section 4). Minor.

## Decisions needed from the project lead
1. **`A⁺` of a gluon pair.**
   - (A) H3 clause: a gluon-only target amplitude has no `+` component (`gluon_pair_plus` of the code study). Then `M̃ = M`, issues 1–3 vanish, and [RG.5] and H5 keep their form. Cost: covariant-gauge targets are outside the theorem.
   - (B) Rewrite `M → M̃` for a general target: a corollary of (A) by the Ward identity of section 2, with H5 assumed for the cut-off `M̃` target (section 6).
   - (C) H5 for the sum of the four graphs, two new regions, `G^{+j}` in the projection.
   - **Recommendation: (A) now, (B) as a separate corollary afterwards.** (B) is sound for arbitrary `M`, so (A) loses no generality in the end. State in the paper that until (B) the gluon target is in the gauge `n·A = 0`.
2. **`k² → 0`.** (A) Strengthen `spacelike` to a gap, `k² ≤ −c (k⁺/P⁺)² m²` with `c > 0`, as for a stable target. (B) Leave it; H5 excludes the bad targets. **Lead's check:** the witness does not survive: `spacelikeQuarkTarget` has the cutoff `min 1 (max 0 (−k⁻))`, so its amplitude is nonzero for `k_T = 0`, `k⁻ → 0⁻`, where `k² → 0`. (A) needs a new cutoff and repairs in `SpacelikeWitness.lean` and `WitnessDimReg.lean`. **Recommendation of the study: (A) if the H3 witnesses survive**, since it would cover the quark limitation of B103 too. Otherwise (B) with a sentence in the paper. H3 is an approved statement.
3. **Approximator** (changes Q-I5 for gluons): transverse projection of each gluon, sign `+`, no `1/(d−2)`, and the gluon projection also in the nested term. **Recommendation: yes**, as in the code study.
4. **`Z_{qg}` clause** in H2 with the value of section 5. **Recommendation: yes**, together with `Z_one`.
5. **Convention of the pair**: `M^{μν}_{ab}(k) = ∫d⁴z e^{ik·z}⟨P|A^ν_b(0)A^μ_a(z)|P⟩`, full propagators, contravariant. It gives factor 1 in section 5. **Recommendation: adopt.**

## Lemma list for Lean
Assuming decisions 1 (A), 3, 4. Lines are estimates [?]; names are suggestions. Order as listed.

| ID | Statement | Proof idea | Lines |
|---|---|---|---|
| G2.w1 | `ū(p₁)(A₁+A₂)·k v(p₂) = 0` as a matrix identity `p̸₁(…)p̸₂ = 0`, `p₁²=p₂²=0`, `r₁²,r₂² ≠ 0` | `r̸r̸ = r²`, `p̸p̸ = 0`; only needed for 1 (B) | 80 |
| G2.w2 | `Σ_graphs H·M = Σ_graphs H·M̃` | bilinear expansion and G2.w1 on each side; only for 1 (B) | 150 |
| G2.k1 | `r₁² = −(κ² + yzV)/y`, `r₂² ≤ −c Q²` in the collinear region | algebra of light-cone components | 80 |
| G2.t1 | the two traces of section 4, in `d` | reuse [G.37.G1], [G.37.G3] | 100 |
| G2.t2 | `∫ H^{ij} = δ^{ij} ∫H^{ll}/(d−2)` in the `r = 2` split | second and fourth moments of the split measure: `⟨v_iv_j⟩ = δ_ij/(d−2)`, `⟨(v²)²⟩ = 2/((1−ε)(2−ε))` | 250 |
| G2.h1 | `{T}` summed over the 4 graphs `= w_i ∫d⁴k/(2π)⁴ M^{jj} C_i(x/ξ,ε)`, `Re ε < 0` | G2.t1, G2.t2, Beta integrals; `C₂` = [G.37.G9] | 700 |
| G2.h2 | `C₁ = ½C₂ − 8L_ε z(1−z)B₂/(1−ε)` | as [P4.h14.e0] for quarks | 100 |
| G2.h3 | `η → 0` for `Re ε < 0` | domination by `[y'(1−y')]^{−1−Re ε}` | 200 |
| G2.h4 | continuation to `0 < ‖ε‖ < 1` | closed form is analytic; [G.37.G8], [G.37.G10] | 100 |
| G2.g1 | `pdfBare T 0 .gluon ξ = ∫d⁴k/(2π)⁴ δ(k⁺−ξP⁺) k⁺ M^{jj}` | evaluate the order-0 operator graph | 250 |
| G2.g2 | `{T}` term `= w_i · conv C_i(ε) f⁰_g` | G2.h1, G2.g1, Fubini, `dξ/ξ` | 150 |
| G2.q1 | `{T,x,y}` of `11*` = Born hard factor × quark PDF ladder; mirror for the antiquark | integrand equality as [P4.h11.c] | 600 |
| G2.q2 | PDF graphs `12`, `21`, `22` are 0 | `M^{+ν} = 0` | 80 |
| G2.q3 | nested `T_{T}T_{T,x,y} = 0` | scaleless integral, as for quarks | 150 |
| G2.c1 | crossed graphs: only region `{T}` | enumeration, exists in part ([P4.h10.a.d12]) | 80 |
| G2.m1 | `C_i(ε) + c₀(S_ε/ε)P_qg → C_i^{ms}`, bounded on `[x,1]` by `C(1 + |ln(1−z)|)(1−z)^{−s}` | expansion of `B₁`, `B₂` | 200 |
| G2.m2 | gluon part of [P4]: `Σ regions − Σ C⊗f → 0` | section 7 algebra, G2.m1, dominated convergence, `FiniteFor`, `Z_{qg}` | 250 |

Good early tests, before the long proofs: G2.t1 against the numbers of section 4, G2.g1 on a Gaussian pair, and the sign of G2.h1 against [G.37.G9].

## Not covered
- The 4-d pointwise bound of the remainder with the nested term (H5 for the ladder) was not tested; only `l`-integrated quantities were.
- One target species at a time; no `qqg`-type legs. Nothing about `f_g` at order two or `Z_gq`, `Z_gg` (code-I5).
- Lines and names in the lemma list were not compared with a prototype.
