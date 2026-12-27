# Study: pointwise test of H5 for the photon-gluon graphs at d = 4 (2026-12-27)

Closes the "not covered" item of `NOTES/study-gluon-physics.md`. Script: `scripts/gluon_pointwise.py` (`python3 -I`, numpy, 2 processes; default about
a minute, argument `all` 130 s; the tables are from the `all` set). No Lean change. **[P]** paper, **[N]** numerics, **[?]** open.

## 0. Result
- **V2 passes** every clause tested, for the ladder and the box, all four targets, F₁ and F₂. Define V2 (section 4). [N]
- **V0** (code read literally) fails for every target. **V1** (signs fixed, average kept) passes only for `M^{ij} ∝ δ^{ij}`. [N]
- **The quark control fails for the merged definition** as soon as the target has a `γ_T` or a `γ⁻` component (section 3). It passes for a pure `φ⁺γ⁻`
  target, and for all three if the nested term also projects the target pair. Not a gluon question, and it concerns a decided item (B65 (n)). [N, P]
- Nothing tested fails for every variant. Not tested: section 5.

## 1. Set-up
- Per forward graph one cut survives: any other cut has both target legs on one side, so the left plus momentum is 0 and H3 `support` gives 0. [P]
- `P⁺ = m = 1`, `x = .2`, `Q = 10² … 10⁵`. Fixed `(k⁻, k_T)`: `(−.35; .5, −.4)`, `(−1.2; −.3, .9)`, `(−.05; .15, .1)`. Variables `(l⁻, l_T)`, no `l`
  integral in C1, C2. `k⁺` comes from the cuts and differs between exact and region terms, as in [GE.E15m6]. Target `= k⁺(1−k⁺)³ × tensor`.
- Tensors, `M^{+ν} = 0`: (a) `δ^{ij}`; (b) `k_T^ik_T^j − ½δk_T²`; (c) positive hermitian rank 2 in `ij`; (d) the same with `M^{−i}, M^{−−} ≠ 0`.
- `l = p₂` on the ladder (chord `x–y`, assumes the routing repair I6). Box: all four chords reduce to two cases (`k⁻, k_T` through `p₁` or `p₂`), both run.
- `λ*`: ladder `max` over `p₂, r₁`; box `λ* = Q`, since its only region `{T}` is maximal.
- Checks [N]: exact `11*`, `12*` against `gluon_fusion_lib.traces`: ratio 1 to 2e−9. `22*(l=p₁) = 11*(l=p₂)` and `21* = 12*` mirrored, to rounding (one
  point, separate check, not in the script): so the mirrors were not run.

**Criterion** (in the script before the first run). H4 leaves `E` free, so with `coll = Γ − T_cΓ`, `max = T_TΓ − T_TT_cΓ`, `rem = coll − max`, H4 and H5 can both
hold iff `E_min = max(|coll|,|max|)(Q/λ)^a + |rem|(λ/m)^b` has a power-suppressed weighted integral [P]. With `a = b = ½`, `E₀ = 1/(l⁻(l⁻+m²))`:
- **C1** `max(|coll|,|max|)/((λ/Q)^aE₀)` for `λ < √(Qm)` (ladder), **C2** `|rem|/((m/λ)^bE₀)` for all `λ` up to `Q`: sup grows by less than 2 over 3 decades of `Q`;
- **C3** `|rem|` per unit of `ln l⁻` falls at `l⁻ → 0` (exponent > ¼) and `l⁻ → ∞` (< −¼);  **C4** `W(Q) = ∫ weight · E_min` falls faster than `Q^{−1/4}`.

**Criterion not changed. Script changed once:** in the first run C4 failed in every row, control included. Cause: `q⁻ − l⁻` lost its digits near `l⁻ = q⁻` in
the Monte Carlo for `W`. `p₁⁻` is now a separate variable. The sample was also halved and the `l⁻` grid cut from 60 to 45 points, for run time. C1 to C3 gave the same flags before and after.

## 2. Gluon graphs [N]
Exponents are the worst over F₁, F₂ and the three `k`. Collinear, overlap, hard: exponent in `Q` of the sup of the quantity over `E₀` at `l⁻ ~ m²`, `~ Qm`, `~ Q²`
(collinear: `max(|coll|,|max|)` for the ladder, `|rem|` for the box; otherwise `|rem|`). `{T}`, nested, difference: exponent in `l⁻` per `ln l⁻` at `l⁻ → 0`.

| Graph | Variant, target | collinear | overlap | hard | `l⁻→0` | `l⁻→∞` | `{T}`; nested; diff. | `W` | fails |
|---|---|---|---|---|---|---|---|---|---|
| ladder | V0, a, b, c | 0 | 0 | 0 | 0 | −.5 | 0; 0; 0 | +.05 | C1 C3 C4 |
| | V0, d | 0 | 0 | 0 | **−1** | −.5 | 0; −1; −1 | 0 | C1 C3 C4 |
| | V0K, a, c, d | 0 | 0 | 0 | 0 | 0 | 0; none; 0 | +.04 | C1 C3 C4 |
| | V0K, b | −2.0 | −1.05 | 0 | .8 | 0 | 0; none; 0 | 0 | C2 C3 C4 |
| | V1, a | −2.0 | −1.5 | −1.0 | 1.0 | −.5 | 0; 0; 1 | −.50 | **pass** |
| | V1, b | −2.0 | −1.05 | 0 | 1.5 | 0 | 0; 0; 1 | 0 | C2 C3 C4 |
| | V1, c, d | −2.0 | −1.05 | 0 | 1.0 | 0 | 0; 0; 1 | −.01 | C2 C3 C4 |
| | **V2, a, b, c, d** | −2.0 | −1.5 | −1.0 | 1.0 | −.5 | 0; 0; 1 | −.50 | **pass** |
| box, both flows | V0, a to d | −2.0 | −1.05 | 0 | 1.0 | no support | ≥ 1; –; ≥ 1 | −.03 | C2 C4 |
| | V1, a | −2.0 | −1.5 | −1.0 | 1.0 | no support | ≥ 1; –; ≥ 1 | −.53 | **pass** |
| | V1, b, c, d | −2.0 | −1.05 | 0 | 1.0 | no support | ≥ 1; –; ≥ 1 | −.03 to −.07 | C2 C4 |
| | **V2, a, b, c, d** | −2.0 | −1.5 | −1.0 | 1.0 | no support | ≥ 1; –; ≥ 1 | −.53 | **pass** |

- V0 is the code read literally. **V0K** is V0 with nested term 0, i.e. the K-gluon reading of code-I2 for `M^{+ν} = 0`.
- **Correction to code-I2** [read in Lean]: in 4 d `gluonLineNum` returns `δ_{μν}` on a target line before it looks at `gnum`, so the K-gluon mark on a target gluon has
  no effect. The literal nested term contains the full `M^{μν}`, not zero. For `M` with `i, j` components only it equals the V2 nested term. It is wrong because of
  `M^{−ν}`: row V0, d diverges like `1/l⁻`. The `d`-dimensional evaluator was not checked for this. [?]
- **`l_T → 0` pole**: at fixed `l⁻` there is none, since `r̂₁² = −2k̂⁺l⁻`. With `l_T² < 2l⁻` the singularity is at `l⁻ → 0`. There `{T}` and nested are each
  logarithmically divergent, and the difference converges with one power of `l⁻` (V1, V2). In V0 they add, because of the sign. [N, P]
- **Exponents seen for V2**: `coll, max ~ (λ/Q)²` at `λ ~ m`; `rem ~ m/Q` at `λ ~ Q`, `~ (m/λ)(λ/Q)²` in the overlap. H5 was tested only at `a = b = ½`.
- **V0 and V1 cannot be repaired by smaller `a, b`**: `∫|rem|` over `λ ~ Q` (V1) or `∫|max|` over `λ ~ m` (V0) stays of order 1, and both enter `W` for all `a, b`. [P, N]
- V1 fails only pointwise: the dropped `H^{ij}(M^{ij} − ½δ^{ij}M^{ll})` integrates to 0 over the angle of `l_T` (physics note, section 3).

## 3. Control: quark-target ladder [N]
`Φ = φ⁺γ⁻ + φ⁻γ⁺ − φ_T·γ_T`. "code" = nested term with one projection (B65 (n)), so the target pair keeps the full `Φ`. "proj" = nested with `Φ → φ⁺γ⁻` as well.

| Target | Nested | collinear | hard | `l⁻→0` | `W` | |
|---|---|---|---|---|---|---|
| `φ⁺` only | code = proj | −2.0 | −1.0 | 1.0 | −.51 | pass |
| `φ⁺, φ_T` | code | 0 | −1.0 | **−.5** | −.01 | fails C1 C3 C4 |
| | proj | −2.0 | −1.0 | 1.0 | −.51 | pass |
| `φ⁺, φ⁻` | code | 0 | −1.0 | **−1.0** | −.01 | fails C1 C3 C4 |
| | proj | −2.0 | −1.0 | 1.0 | −.51 | pass |

- **Script suspected first.** The nested numerator in closed form is `2[φ⁺l_T² + 2x²φ⁻ ± 2x l_T·φ_T]` over `(2xl⁻ + l_T²)²` [P]; the script reproduces it at two points. `{T}` has only
  the first term, so `T_T − T_TT_c` keeps the other two. The powers `−1` and `−½` follow. The `φ_T` term averages to 0 over the angle, but `Integrable` is absolute.
- **Reading of the code**: `approxTerm {T}` on a term with a projection adds none (`addPair`), `pairEdges` then holds only the inner lines, `quarkLineMat` is 1 on target lines.
- **Consequence** [P]: with these definitions H5 `integrable` and `collinear` exclude every target with `φ_T ≠ 0` or `φ⁻ ≠ 0` on a set of `k` of positive measure, e.g. `Φ ∝ k̸`. The
  recorded limitation (H5 docstring, B105) is narrower: `γ⁻` component at `k⁻ = 0`. Whether that text was meant to cover this is for the lead. [?]
- Only the ladder was tested. B65 (n) was chosen so that `T_TT_cV` matches `T_cV` in the vertex graph; whether "proj" keeps that is not checked. [?]

## 4. Definition to use: V2
Region `{T}` (alone, and in the nested term), with `k̂ = (k̂⁺, 0, 0_T)` in the hard part and the blob at `(k̂⁺, k⁻, k_T)`:

    T_T:     H_{μν}(k) M^{μν}(k)  →  + Σ_{i,j ∈ {1,2}} H_{ij}(k̂) M^{ij}(k̂⁺, k⁻, k_T)              no ½, no δ^{ij}, sign +
    T_T T_c: (γ⁻/2) tr[(γ⁺/2) r̸̂₁ γ_i p̸₂ γ_j r̸̂₁]/(r̂₁²)² · M^{ij}(k̂⁺, k⁻, k_T),   r̂₁ = (xP⁺, −l⁻, −l_T),   i, j ∈ {1,2}
    rem = Γ − T_TΓ − T_cΓ + T_TT_cΓ  (ladder),   rem = Γ − T_TΓ  (box)

- `pairFactor`, gluon clause: `(if μ ∈ {1,2} then L_L μ else 0) * (if ν ∈ {1,2} then L_R ν else 0) * δ_colour * δ_colour`, where `L_L μ` is `gluonLineNum … hL (sp hL) μ`, same for `ν`.
- `approxTerm`, gluon case: test "no *gluon* projection in `t.pairProj`" instead of `isEmpty`. Then sum over `gl, gr` and prepend `.gluon gl gr`, keeping the `.quark hl hr` of `T_c`.
- **K-gluon rule for the nested term**: the pair `gl, gr` is excluded (`kGluonsExcept A {pair gl, pair gr}`), exactly as in the non-nested term. All other gluons entering from `A`
  are K-gluons; here there are none.
- These agree with option (A) of decision 2 in `study-gluon-code.md`. They change Q-I5 and B65 (n) for gluons, so they need the project lead's approval.

## 5. Not covered
- `M^{+ν} ≠ 0`: excluded here. Single graphs then grow like `Q²/m²` for any variant (physics note, section 2), so H5 per forward graph fails; needs decision 1 of the code note.
- `k² → 0` at `k·M·k ≠ 0` (H5 `integrable`) and the integral over `k`: only three fixed `k` were used. The dependence on `k` of the constants is not bounded. [?]
- H5 `dimReg`, the PDF side, quark-target graphs other than the ladder, targets with a jump or low regularity in `k⁺`. [?]
- Numerics at `x = .2` and four values of `Q`. This is evidence for the bounds, not a proof.
