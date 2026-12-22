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
