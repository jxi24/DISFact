# Evaluation variables for the region terms at k = 2 (study for B99)

**Summary**
1. B99 is real for the evaluator's rules, and wider than reported: the struck line and the vertex/interference orderings fail, the rung does not.
2. One cause: at `P̂⁺ = 0` the virtual loop collinear to the struck quark sits at `l⁺ = 0`. A function of `(l⁺, l_T)` cannot carry it.
   It is the zero mode of B21, and it affects the UV poles as well as the integrability.
3. Missing `dl_T²/l_T²` coefficients, relative to `T₀Born` (`a = C_F g² S_ε/(16π²)`, `δ₂ = −a/ε`): 1a (struck, both sides), 2a (vertex, per side).
4. So [R.15a.3.p3] has the wrong pole for the vertex region terms today (`+1a` where `−1a` is needed), not only for the struck line.
5. Option (A), variables `(k⁻, k_T, l⁻, l_T)` with virtual loops integrated over `l⁺`, passes every check on all four orderings.
6. It must be used for `Γ` as well as for `T_RΓ`. With `Γ` left in `(k⁺, l⁺)`, `integrable` holds but the pointwise clauses `collinear`, `hard` fail.
7. In (A) a zero mode moves to the target side (`l⁻ = 0`), in `T₀V` and `T₀C_xV`. It cancels between them, so only the sum of the
   region poles is right: struck `+1a`, vertex `−1a`, as needed. A pole identity term by term does not hold.
8. (A′), (B) and (C) fail or are incomplete, see §5. (D), Collins's own variables, is (A).
9. Dim-reg values are the same in both orders; checked in closed form for `C_{T,x}V`, the only case where it is not obvious.
10. So (A) can be limited to the 4-d side (`termEval`, `uvSub`), with [GE.15] and P4 untouched: "(A-4d)". This is the recommendation.
11. H1–H5 keep their texts, but the meaning of `ℓ` in [G.31a], [RG.12] changes: it needs approval as a definition change.
12. Not covered: gluon-target graphs, `ξ ≠ 1`, any run of the Lean evaluator, and the uniform outer bound asked by `dimReg`.

Labels: **[S]** `scripts/b99_options_check.py` (re-implements the rules with Dirac traces, does not run Lean); **[P]** paper;
**[D]** read off the Lean definitions; **[C]** Collins. `V`/`R` = virtual/real cut, `T₀ = T_{T}`, `C_x = C_{T,x}`, `y = l⁻/q⁻`,
`F(k⁺)` = blob at fixed `(k⁻, k_T)`. The right-hand orderings are complex conjugates of the left-hand ones.

## 1. Is the B99 script faithful? [D]
Yes, on the points that matter:
- `hardMap` [GE.E14m]: `k̂⁺` from `p̂² = 0` of the hard cut line, blob at `(k̂⁺, k⁻_exact, k_T)`, factor `π θ(p̂⁻)/(|α||p̂⁻|) · |∂k⁻/∂ℓ⁺|`. Same in the script.
- `minusValue` [LF.27a]: damping analytic in the upper half plane, so the upper residues without arc term. Same. If all poles lie on one
  side the value is `0` or a constant in `l_T` ([S] check 2a); the constant is removed by `F₀` in `uvSubtractionRay`.
- `termEval` [GE.14]/[GE.14r]: `½` per side, `uvSub` at fixed `l⁺`. Same.

## 2. Why the current rule fails [P][S]
In `T₀Γ` the final state has `P̂ = (P̂²/(2q⁻), q⁻, 0_T)`.
- `R`: `P̂² = l_T²/(y(1−y))`, `l⁺ = l_T²/(2q⁻y)`: contribution `c(y)/l_T⁴` at `l⁺ ∼ l_T²`.
- `V`: `P̂² = 0`. At fixed `l⁻` the `l⁺` integral gives `−c(y)/l_T²` for every `0 < y < 1`, but all its weight is at `l⁺ = O(l_T²)`.
  At fixed `l⁺ ≠ 0` and `l_T → 0` it is absent.

| Ordering, region terms only | rate at `l⁺ ∼ l_T²` in `(l⁺, l_T)` | coefficient of `dl_T²/l_T²` left over after `∫dl⁺` (constant blob; vertex: `−T₀ + T₀C_x`), units `a T₀Born` |
|---|---|---|
| struck `−T₀` | `l_T⁻⁴`: log divergent | −0.9995 (−1) |
| vertex `−T₀ − C_x + T₀C_x` | `l_T⁻⁴`: log divergent | +1.987 (+2) |
| rung `−T₀ − C_xy + T₀C_xy` | falls: fine | — |

Adding `Γ` changes nothing: it is `O(l_T⁻²)` there. The second column shows that the failure is not only pointwise.

**UV poles, same cause.** Coefficient of `dl_T²/l_T²` at large `l_T`, integrated over the loop fraction, relative to Born, units `a`:

| | `S` (both sides) | `T₀S` | `V` | `T₀V` | `C_xV` | `T₀C_xV` | regions, struck | regions, vertex |
|---|---|---|---|---|---|---|---|---|
| covariant | −1 | −1 | +1 | +1 | | | +1 | −1 |
| current `(l⁺)` | −1 | **0** | +1 | **−1** | equal | equal | **0** | **+1** |
| (A) `(l⁻)` | −1 | −1 | +1 | −1 | +2 | 0 | +1 | −1 |

"Regions" is `−T₀` or `−T₀ − C_x + T₀C_x`. It must cancel the counterterm graph's region term. The `−1` for `T₀V` agrees with B21
(covariant ½, region II only: −½). In PR #167 the pole of `T₀V` was taken "by covariance" and checked at `K⁺ ≠ 0` only (B62, item 2 of the pairs).

## 3. Option (A)
Rule: the coordinate of each loop is `(ℓ⁻, ℓ_T)`. Cut lines fix plus components by `p⁺ = p_T²/(2p⁻)` with factor `π θ(p⁻)/p⁻`. Free plus
components get the value [LF.27a]. For a term with `hardPlus`, `k̂⁺` comes from the hard cut line as now; `k⁻` is a coordinate, so
there is no slope factor. `uvSub` is taken at fixed `l⁻`.

**Singular corners and what cancels them** [P], all confirmed by [S] (scan of 44 directions `l⁻ ∼ λᵃ`, `l_T ∼ λᵇ`, both signs of `l⁻`,
and the endpoints `l⁻ → k⁻, P⁻, q⁻`):

| Corner | `Γ` | Region terms |
|---|---|---|
| final-state collinear, `0 < y < 1` | `l_T → y P_T`: `R + V` | `l_T → 0`: `T₀R + T₀V` |
| same for the K-gluon, `l_T → 0`, any `l⁻ > 0` | — | `C_xR + C_xV`; `T₀C_xR + T₀C_xV` |
| initial-state collinear, `l⁻ ∼ l_T² → 0` | none (`k² ≠ 0`) | `T₀ − T₀C_x` in each cut; rung `T₀ − T₀C_xy` |
| soft, `l⁻ ∼ l_T → 0` | none | `T₀ − T₀C_x` in each cut |
| `l⁻ → ∞` at fixed `l_T` (`l⁺ → 0`, rapidity) | support ends at `P⁻` | `C_xR + C_xV`, `T₀C_xR + T₀C_xV` |
| UV with `l⁻ ∼ l_T² → ∞` | blob or support | `C_x − T₀C_x` in each cut; rung `C_xy − T₀C_xy` |
| UV, `l_T → ∞` at fixed `l⁻` | `uvSub` | `uvSub` of `T₀V` on `(0, q⁻)`, of `C_xV` on `(k⁻, 0)` |

Closed forms with `D = y(1−y)Q²`: `T₀V ∝ N/(l_T²(l_T² + D))`; `T₀R` has the same denominators and opposite sign, with `F(k̂⁺)` at
`k̂⁺ = −q⁺ + P̂²/(2q⁻)`. So `T₀R + T₀V ∝ F(−q⁺ + P̂²/(2q⁻)) − F(−q⁺)` at leading power: the plus distribution. It needs `F` Hölder in `k⁺`
at fixed `(k⁻, k_T)`, which H3 gives in the interior of the support.

- **(i)** Region terms alone: integrable on all orderings. [S]. Two other points `(k⁻, k_T, Q²)` were tried by hand: the first is
  clean, the second (`Q² = 50`) is flagged only at `l⁻ ∼ λ^{−1/2}`, where the scan (`l⁻ ≤ 70`) has not yet left the support `l⁻ < q⁻ = 83`.
- **(ii)** `Γ` and the region terms are separately integrable, so `integrable` would survive with `Γ` in the old variables. The pointwise
  clauses would not. Already for Born, `Γ` is a function of `k⁺` and `T₀Γ` of `k⁻` at the same coordinate value [P].
  With both in the new variables, `|Σ|/Σ|terms|` falls like a power of `Q` cut by cut (hard `l`: 1e-1 → 2e-2 → 2e-3 for struck `R`
  at `Q² = 10, 10³, 10⁵`; target-collinear `l`: 5e-3 → 7e-5 → 7e-7 for vertex `R`) [S]. No change of variables per term is needed.
- **(iii)** Struck: `+½δ₂ T₀Born` per side comes out of `T₀S` alone. Vertex: the needed total comes out of the three region terms together
  (`+1 − 2 + 0 = −1`), not of `T₀V`. [R.15a.3.p3] has to be proved for the sum.
- **(iv)** Dim-reg values. The parts lost at `l⁺ = 0` or `l⁻ = 0` in `T₀` terms are `δ × ∫d^{2−2ε}l_T/l_T² = 0`. `C_xV` has no such part but
  is rapidity divergent, so the order could matter. At `k_T = 0`, `t = l_T²/|k²|` it is, up to a common factor,
  `1/(t(1+u+t))` for `l⁻ = u|k⁻| > 0` and `−t/((1−v+t)(v(1−v)+t))` for `l⁻ = −v|k⁻|`, `0 < v < 1`. The `t`, then `u, v` integrals give
  `π/sin(πε) · B(−ε, 2−ε)`, the value of the `l⁺` order `∫dx (1−x)/x · 1/(t + x(1−x))`. [P], formulas checked by [S]. `k_T ≠ 0` not done.

## 4. Two ways to implement (A)
- **(A-full)**: [GE.14] and [GE.15] both in the new variables. The hard-cut lemmas lose the slope, but [P4.h7]'s Born cut lemmas, the
  one-loop H/PDF split and every `termEvalDAt` user are redone. The PDF side stays at fixed `k⁺`, so P4 needs the identity of (iv) in Lean.
- **(A-4d)**: only the 4-d value and the `uvSub` values change. `evalD`, `disSum`, `regionTermValue` and P4 stay as they are. The identity
  of (iv) is then needed once, inside the one-loop proof of `dimReg` ([R.15c]).

| Definition | Old → new in (A-4d) |
|---|---|
| [GE.E15] `termEvalAt` | plus coordinates, `cutJac · minusValue(dm⁻)` → minus coordinates, `∏ π θ(p⁻)/p⁻ /abs(det A)` · [LF.27a] over the free plus components |
| [GE.E14m] in 4-d | `(k̂⁺, abs(∂k⁻/∂ℓ⁺) · …)` → `k̂⁺` as now, factor `π θ(p̂⁻)/(abs(α) p̂⁻)`; the old `hardMap` stays for [GE.15] |
| [GE.E30], [GE.E30a,b] `uvRayInput`, `uvBarInput` | fixed `l_u⁺` → fixed `l_u⁻` |
| [R.15a.d1a] `uvSubValueD` | `∫dl_u⁺` and outer `(k⁺, k_T)` → `∫dl_u⁻` and outer `(k⁻, k_T)` |
| [G.31a], [RG.12d,e] | types and measure unchanged; `(ℓ j).1` is documented as `ℓ⁻` for 4-d DIS integrands |
| [RG.12] `regionScale` (so `λ*`) | line's `k⁻ = k_T²/(2k⁺)` from `(ℓ⁺, ℓ_T)` → line's `k⁻` read off the coordinates `(ℓ⁻, ℓ_T)` |

H4/H5: no word changes, but their `ℓ` is the new coordinate and `λ*` ([RG.12], also in H4's `envelope_bound`) is a new function of it. This
changes what H4 and H5 say, so it needs the project lead's approval.

**k ≤ 1.** The dim-reg values and P4 do not change. The 4-d Born integrands change by the substitution `k⁻ = k_T²/(2(k⁺+q⁺)) − q⁻`, whose
Jacobian is exactly the present slope factor, so all integrals are the same and the pointwise formulas are not. A variant keeps them: define the
new 4-d value as the pullback along `k⁻ = k_T²/(2(k⁺+q⁺)) − q⁻`, `l⁻ = l_T²/(2l⁺)`. It equals the present one at `k ≤ 1` and has the same
integrals at `k = 2`, but the map refers to the routing. Not worked out for general chords.

## 5. Alternatives
- **(A′) keep `(k⁺, l⁺)`, change the on-shell map.** Fails. [P] With `P̂² = 0` for both cuts the real cut has no phase space. A common map
  of `(k, l)` that leaves `l⁺` as coordinate leaves `T₀V` without a `l_T⁻⁴` term at `l⁺ ∼ l_T²`. The map `l⁻ = (l⁺/K⁺) q⁻`, which copies the exact graph,
  restores the collinear corner, but evaluates `T₀R` at another momentum than `Γ_R` in the hard region (`y` = 0.675 against 0.250 at one point [S]),
  so `hard` fails.
- **(B) local final-state subtraction on real cuts.** Struck: works, with the pole `½δ₂` per side put into [R.15a.d1r] by hand.
  Vertex: incomplete. The left-over is `2a` with the soft corner attached, the virtual region terms are also `l_T⁻⁴` there and have support
  at `y > 1`, and the blobs of `R` and `V` sit at `k⁻` differing by `y q⁻`. It needs a second subtraction for `V`, and the pole `−2a` by hand.
- **(C) state H5 after the hard-loop integral.** Fails in the current variables: the coefficients of §2 (−1, +2) survive the `l⁺` integral, and
  the poles stay wrong. If the hard loop were integrated in dim reg first, the statement would say nothing pointwise in `l`: `integrable` would hold
  only on `(k⁺, k_T)`, `collinear`/`hard` would lose their region-by-region content (`λ*` depends on `l`), and R.15's step
  from the envelope to the integral would need a new H4. Not worked out further.
- **(D) Collins.** [C] §8.2.2, (8.6): `U` sees `k̂ = (ξP⁺, 0, 0_T)`; `k⁻` and `k_T` are integrated in `L` at fixed `ξ`; the limits on `ξ` are taken as `x−`, `1+`
  because of singularities at `ξ = x`. §9.9.2: the final-state collinear divergence is "at `z → 1`, with `θ` fixed", with `k₁⁻/q⁻ = (1 − cos θ)/2`, and it
  cancels against the virtual graph after the average over `z`. So the fixed variables are `y` and the blob's `(k⁻, k_T)`, and the `k̂⁺`
  integral does the cancellation: this is (A). He evaluates the graphs separately in dim reg and gives no integrand-level formula.

## 6. Users and cost
Counts by `grep` on this branch (files/lines), estimates are rough.

| | `termEvalAt` | `uvRayInput` | `uvBarInput` | `uvSubValueD` | `hardMap` | `termEvalDAt` |
|---|---|---|---|---|---|---|
| main | 7/31 | 3/8 | 6/25 | 4/11 | 19/202 | 35/234 |
| `agent-p3-k2` (#167) | 6/28 | 3/10 | 23/172 | 12/33 | 44/733 | 34/230 |

- (A-4d) touches the first four columns. On main: `GraphExpr`, `Hypotheses`, `DimRegTermLimit`, `DimRegTreeLimit` (the `d = 4` bridge
  [R.15c.1.h85], also used by `DimRegTreeSplit`, `DimRegRegionSplit`), `WitnessDimReg`, `StruckLine`, `StruckZero`, `UVCancel`, `UVCancelNonCt`,
  `RemainderPieces`, `LowOrderBubble`. [LF.*] is reused with plus and minus exchanged.
- (A-full) also touches the last two: [P4.h7.h24–h53] (`hardMap_target_bornHandbag` and mirrors), [P4.h7.h68–h72], [P4.h8.s2.z23], [R.15a.3.p2h–p2m], the B80 hard cut.
- PR #167 needs the change in every option: its uv values for `T₀V`, `C_xV`, `T₀C_xV` change, including the pointwise `C_x`/`T₀C_x` pairing
  ("same `A₀`"), which holds only in the old variables. The Dirac chain and photon-trace lemmas should survive, `vertexLeft_hardMap*` partly.

| Option | Agent runs (estimate) | Remaining risk |
|---|---|---|
| (A-4d) | 6–10, plus 5–10 for #167 | identity (iv) at `k_T ≠ 0`; uniform bound in `dimReg` |
| (A-full) | 12–20, plus 5–10 for #167 | same, and P4 at k = 2 |
| (B) | 3–5 struck; vertex unknown | vertex subtraction not found |
| (C) | not estimated | changes H4/H5; fails as it stands |

## 7. Checks before the change, and the definitions of (A-4d) (branch `claude-b99-a4d`, 2026-12-22)

### 7.1 Check 1: the dim-reg identity at `k_T ≠ 0` holds
**`C_{T,x}V`** [P]. Up to factors, with `k⁺ > 0`, `n = 2 − 2ε`:
`I = ∫dl⁺dl⁻dⁿl_T (k⁺ − l⁺)/[(l² + i0)((k−l)² + i0)(−l⁺ + i0)]`. Write the two quadratic propagators with parameters `ρ(1−x)`, `ρx`:
1. The `l_T` integral at fixed `l^±` gives `ρ^{−n/2} e^{−iρx(1−x)k_T²}`: this is the only place where `k_T` enters.
2. The `l⁺` integral at fixed `l⁻` gives, times `e^{2iρxk⁺(k⁻−l⁻)}`, two terms: `−2πi k⁺ θ(l⁻ − xk⁻)` (pole `l⁺ = 0`) and `π δ(l⁻ − xk⁻)/ρ`.
3. The `l⁻` integral of the first is `−(π/(ρx)) e^{iρx(1−x)k²}`, of the second `(π/ρ) e^{iρx(1−x)k²}`. Sum: `−(π/ρ) ((1−x)/x) e^{iρx(1−x)k²}`.
4. This is the integrand of the `l⁺` order. Result: `Γ(ε) B(−ε, 2−ε) (−k² − i0)^{−ε}` up to the common factor: `k_T` appears only in `k²`, for either sign of `k²`.
- **Continuation.** `x → 0` needs `ε < 0` and `ρ → 0`, `l⁻ → ∞` need `ε > 0`. With an extra `x^δ`, `δ > ε > 0`, everything converges absolutely (after `ρ → −iρ`), so
  Fubini applies; both sides are meromorphic in `(ε, δ)` and regular at `δ = 0`, `0 < |ε| < 1`.
- **Zero modes and arcs.** The `δ` term is spread over `k⁻ < l⁻ < 0` by the `x` integral and is part of the pointwise value there. It
  collapses to `δ(l⁻)` only at `k⁻ = 0`, a null set. Three denominators against numerator degree 1: no arc.
- **Numerically** [S] `scripts/b99_dimreg_order.py` (residues at fixed `(l⁻, l_T)`, then `l_T` in polar coordinates, no Feynman parameters):
  18 points, `k_T = 0, 0.36, 1.5`, two `k⁻`, `ε = −0.3, −0.45, −0.6`, all `k² < 0`: largest relative difference 4e-9, stable under refinement.

**`T₀C_xV` and the virtual cuts of `T₀S`** [P]: they contain only `k̂` and `P̂`, so no `k_T`. `T₀C_xV` at fixed `l⁻` is `∝ θ(l⁻)/(l_T²(l_T² + 2k̂⁺l⁻))`;
its `l_T` integral is `∝ (l⁻)^{−1−ε}`, whose `l⁻` integral is scaleless: `0`, as in the `l⁺` order. `T₀S` (`P̂² = 0`) is `∝ 1/l_T²` at fixed
`0 < l⁻ < q⁻`: `0` in both orders. For `Γ` the struck virtual cut has `P² = 0` and is `∝ 1/(l_T − yk_T)²`: `0` after a shift.

### 7.2 Check 2: the rule and the failure are those of the Lean definitions — by a second transliteration, **not** by a Lean proof
`scripts/b99_lean_rules.py` copies the definitions one by one (tree, chords, routing, `solveLoops`, `approxTerm`, `struckSE`, `hardCut`, `cutJac`,
`hardMap`, line and vertex factors, [LF.27a] residues), each with its line number, on graphs given as data. Against `b99_options_check.py` [S]:
- current rule: 143 nonzero points, new rule: 172, over struck/vertex/rung, all cuts, `Γ`, `T₀`, `C`, `T₀C`: one common constant (−1), largest
  relative difference 3e-8 and 1e-13.
- One difference: where the numerator has degree `n − 1`, [LF.27a] keeps an arc constant for one side of the cut that the older script drops.
  It does not depend on `l_T` and `F₀` of the `uvSub` ray removes it; for these the comparison is of differences in `l_T`.
- The failure is confirmed: `T₀` of the struck graph at `l⁺ = l_T²/(2yq⁻)` has real part `∼ −1.03/l_T⁴`, virtual part only that constant.
- New: labellings whose chord is the loop quark, not the gluon. In the new variables the final-state collinear cancellation holds there too.
- Not covered: the `P^ρP^ρ'` part of the photon weight, general blobs, colour, counterterm graphs. The matrix sums of `termEval` were not reduced in Lean.

**Infrared scan for all labellings** [S] `scripts/b99_label_scan.py`: `Γ` and all region terms, sum over cuts, 378 directions for each chord choice, `λ ≥ 1e-2`,
no `uvSub`, UV corners not scanned. Control: the real cut alone is flagged in every case.
- Clean: struck, vertex, rung with the gluon as chord; struck and rung with a loop quark as chord.
- Vertex with the hard cut quark as chord (12 of 24 vertex orders): 2 directions flagged at the soft-gluon point `l → 0`. Followed to `λ = 1e-5`, the weighted sum
  falls (like `λ^{1/2}` or `λ`), so no divergence, but `C_xR + Γ` cancels badly there. Cause: B94 item 4, not the variables. In this labelling `hardCut` puts the collinear
  gluon on shell instead of the hard quark; `C_xR` then differs from its value in the other labelling at the same momenta (ratio 0.42 at one hard point).
- So the pointwise accuracy asked by H4/H5 should be checked at `k = 2` only after B94 item 4 (A) (quark lines first in the routing), which removes this labelling.

### 7.3 Definitions
The loop choice (`solveLoops`, `cutMat`, `FreeLoop`, `virtFree`, `hardCut`, `targetLoop`) is unchanged. Only which light-front component is given and
which is solved for changes. IDs `[GE.E15m1–6]` are new.

| Definition | Old | New |
|---|---|---|
| coordinates `ℓ j` (type, measure unchanged) | `(ℓ⁺, ℓ_T)` | `(ℓ⁻, ℓ_T)` for 4-d DIS integrands; `(ℓ⁺, ℓ_T)` in [GE.15] |
| [GE.E15m1] `freePartMinus` | `(ℓ⁺, m or 0, ℓ_T)` | `(m or 0, ℓ⁻, ℓ_T)`, `m` the free plus components |
| [GE.E15m2] `cutTargetPlus` | `p⁻ = (p_T² − c²l_reg²)/(2p⁺)` | `p⁺ = (p_T² − c²l_reg²)/(2p⁻)` |
| [GE.E15m3] `cutSolvePlus` | `A⁻¹(p⁻_on − p⁻_free)` | `A⁻¹(p⁺_on − p⁺_free)`; the row of the hard cut line is set to `0` (its loop's plus component is `k̂⁺`) |
| [GE.E15m4] `assembleMinusD` | [GE.E14c] | the solved plus components inserted |
| [GE.E15m5] `cutJacMinus` | `∏ π θ(p⁺)/p⁺ /abs(det A)` | `∏ π θ(p⁻)/p⁻ /abs(det A)`, without the hard cut line, as before |
| [GE.E15m6] `hardMapMinus` | `k̂⁺`, `abs(a) π θ(p̂⁻) abs(∂k⁻/∂ℓ⁺)/(abs(α) abs(p̂⁻))` | same `k̂⁺`, `abs(a) π θ(p̂⁻)/(abs(α) abs(p̂⁻))`: `k⁻` is the coordinate |
| [GE.E15] `termEvalAt` | in `(ℓ⁺, ℓ_T)`, kept as [GE.E15p] `termEvalPlusAt` | `(2π)^{−4L} · cutJacMinus · [LF.27a]` over the free plus components at `hardMapMinus` |
| [GE.E30b] `uvBarPoint` (so [GE.E30a]) | `cutJac`, `hardMap` | `cutJacMinus`, `hardMapMinus`, at fixed `ℓ_u⁻` |
| [GE.E30], [GE.14], [GE.14r], [R.15a.d1a], [R.15a.d1r] | | bodies unchanged; they read the new values, `(ℓ u).1 = ℓ_u⁻` |
| [RG.12.d1] `lineLF`, so [RG.12] | `k⁻ = k_T²/(2k⁺)` | the line's `k⁻` is the combination of the coordinates `ℓ⁻` |

- **Cut matrix.** `p_i^± = Σ_j c_ij ℓ_j^± + …` with the same integers for both components, so `A` is the same. `hardCut` asks that no other cut line
  contains loop `k`, so the other solved plus components do not depend on the row that is set to `0`.
- **Two loops, one cut.** The free plus component `m` is fixed first, then the cut line's plus component is solved, inside the [LF.27a] integral, as now.
- **Damping.** Same operator [LF.27a], `(1 − iεm)⁻¹`. With at least two more denominators than the numerator degree the side is irrelevant; otherwise it changes the
  value by a constant in `l_T`, removed by `F₀`. Not a convention question: no subtracted value depends on it.
- **K-gluon.** `1/(n·l) = 1/l⁺` is now a function of the integration variable. In `C_x`, `T₀C_x` the hard chain is `K̂ l̸ (K̂ − l̂)` with `K̂ = q⁻γ⁺`;
  since `γ⁺γ⁺ = γ⁺γ_Tγ⁺ = 0`, only terms with a factor `l⁺` are left, so there is no pole at `l⁺ = 0`.
- **Target-leg loops** (Q-G3) that no cut fixes are integrated by Lebesgue over `k⁺`. None occurs in the orderings above.
  With more target legs than cuts, H3 bounds the inner integral at fixed `(k⁻, k_T)`: `abs(k⁺) ≤ P⁺` (`leg_support`), growth at most `abs(k⁺/P⁺)^{η−1}`, `η > 0`
  (`decay`) [P]. The small-`k⁺` problem of the outer integral (B15 list) is the same as before. The `η → 0⁺` limit there was not worked out.

### 7.4 Direct rule or pullback along `k⁻ = k_T²/(2(k⁺+q⁺)) − q⁻`, `l⁻ = l_T²/(2l⁺)`? Decision: direct
- Pullback: nothing to redo at `k ≤ 1`, and it is a change of variables common to all cuts, so the pointwise cancellations survive at `k = 2`. But the map needs
  to know which chord is `k`, its sign and its `q`, i.e. the routing; `ℓ` would again not be a momentum component; the lead's text says `(ℓ⁻, ℓ_T)`.
- Direct: the bridge [R.15c.1.h85] `termEvalDAt … 0 = termEvalAt` is no longer true pointwise. It stays true for `termEvalPlusAt`, so the `k ≤ 1` proofs keep
  their integrand and need one new fact, for Born terms only: `∫ termEvalPlusAt = ∫ termEvalAt` with integrability. That is the substitution `p⁻ = p_T²/(2p⁺)`:
  `dp⁺/p⁺ = dp⁻/p⁻` on `p⁺ > 0` for the exact term, `abs(∂k⁻/∂k⁺) dk⁺ = dk⁻` on `p⁺ ≠ 0` for the region term.
