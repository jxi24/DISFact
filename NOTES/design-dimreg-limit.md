# The `η → 0⁺` limit by continuation, and loop variables at k = 2 (B102, B104)

**Status (2026-12-23): implemented** (branch `claude-b102`). Sections 1–4 are the design and the check of 2026-12-22; section 4 found B104, decided (A)
on 2026-12-23. Section 5: check of all region terms with (A). Section 6: definitions as implemented, open work.

1. (E): the `.one` branch of [GE.15d] becomes the function that is meromorphic on a ball around 0 and equals the `η`-limit for `Re ε < 0`.
2. PDF graphs: the hard momentum runs along the hard direction at fixed target legs, on the cut Wilson line if the direction touches it.
   Its plus component is then the pin `ξP⁺`, so `l⁺ = k⁺ − ξP⁺`. This is the lead's rule with `p = k − l` in place of `l` (Jacobian 1).
3. The routing [GE.7] does not change, nor `pinPlus`, `pinMeasure`, or any tree-shape value (`k = 0, 1`, counterterms, two target gluons).
4. DIS region terms with a real cut need one more change that B102 did not see: blob variable `k⁻` instead of `ℓ_k⁺` (B104).

Labels: **[S]** `scripts/b102_limit_and_loops.py`, **[S5]** `scripts/b104_region_terms.py`; **[D]** read off the definitions; **[P]** paper argument, not in Lean.

## 1. Option (E)

`v η ε` = what stands under `limUnder` today in the `.one` branch. New, in `DISFact/DimReg/` (name proposed: `DR.limCont`):

    limCont v ε := if h : ∃ (G, r), ‖ε‖ < r ∧ MeromorphicNFOn G (ball 0 r) ∧
                       ∀ z ∈ ball 0 r, z.re < 0 → Tendsto (v · z) (𝓝[>] 0) (𝓝 (G z))
                   then h.choose.1 ε else 0

| Definition | Old | New |
|---|---|---|
| [GE.15d] `termEvalDBare`, `.one` | `limUnder (𝓝[>] 0) (v · ε)` | `limCont v ε` |
| `.tree`, `.other`, prefactors, [GE.15r] `struckValueD` (tree only) | | unchanged |

- **Uniqueness** [P]. Two candidates `(G, r)`, `(G', r')` agree on the left half of the smaller ball. The ball is convex, so
  `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected` (used for [P0.d25]) gives equality off a discrete set, and normal form makes it
  equality at every point. So the value at `ε` does not depend on the choice. No connectedness of the punctured ball is needed.
- **At `ε = 0`**: the normal-form value, i.e. the limit `ε → 0` if the continuation is regular there, `0` if it has a pole.
- **Practical lemma** (first thing to prove): if `G` is meromorphic at 0 and `v · ε → G ε` for all `ε` near 0 with `Re ε < 0`, then
  `limCont v =ᶠ[𝓝[≠] 0] G`. Proof: shrink to a ball on which `G` is analytic off 0, take the normal form at 0, use uniqueness.
- **Old value where the old limit exists**: if `v · ε → G ε` on `𝓝[≠] 0` with `G` meromorphic at 0 (the rung), old and new agree on `𝓝[≠] 0`. A corollary.
- **Additivity**: if both terms have continuations, `limCont (v + w) =ᶠ[𝓝[≠] 0] limCont v + limCont w`. Only near 0, and not if one of them has none.
  Statements in the project use `𝓝[≠] 0`, so this is enough; an equality for every `ε` needs equal `v` (relabelling: rewrite under the definition).
- **`limUnder` proofs** use the tree branch and are untouched. A `.one` term that is `0` for every `η` stays `0` (`limCont 0 = 0`).

## 2. Loop variables of PDF graphs

The routing keeps the cut Wilson line `p` as a coordinate. The hard direction `c` [GE.E27d] is by definition the one that leaves all target legs fixed.

| Definition | Old | New |
|---|---|---|
| [GE.E27g] `hardShape`, loop `j` for the single direction `c` | first loop with `c j ≠ 0` that is not the cut Wilson line, else `.other` | the cut Wilson line if `c` touches it, else the first loop with `c j ≠ 0` |
| [GE.E29c] `withHard` | `ℓ_j = x`, `ℓ_k = b_k` | for a pinned `j`: `ℓ_j = x`, `ℓ_k = b_k + c_j c_k x` (other cases as now) |
| [GE.E29d] `hardValue`, `pinPlus t j = some x₀` | value `0` | `D.integral (2−2ε) 2` of [GE.E29e] at `ℓ_j⁺ = x₀`; no breakpoints, no `endpointDR` |
| `hardValue`, `pinPlus t j = none` | | unchanged |

- **Choice from the graph**: `j` and `c` are those the routing gives; `b` is then `±k` for every labelling, `x = p`, and the legs do not depend on `x`.
- **Jacobian** 1; **range** of `k⁺`: `θ(l⁺)` of the cut gluon gives `k⁺ > ξP⁺`, the blob gives `k⁺ < P⁺`. The outer integral is over `(k⁺, k_T)`.
- **Transverse**: `D.integral` over `p_T` at fixed `k_T`, which is the `l_T` integral by translation. The gluon carries `l_reg` once, the legs do not.
- **Virtual graphs**: `c` does not touch the Wilson line, `ξ` pins `k⁺` through the outer measure, everything as today.
- [S] part 1: for the virtual, real Wilson and rung graphs all of this holds for 120 of 120 vertex labellings (random half-edge labels). The map from the
  integration variables to `(k, l)` has determinant ±1 and the same `l = k − p`, so the value is the same for all labellings. This is an argument on the
  map; the integrals were not computed 120 times.
- **B94 item 4** (quark lines first in the routing) is not needed for this change, so it stays a separate step. It is still needed for DIS.

## 3. Checks of the PDF side [S]

- **Kernel** (part 2), off-shell `k` with `k_T ≠ 0`, random complex 4×4 target matrix `M`, coefficient of `dl_T²/l_T²` relative to `tr(M γ⁺/2)`:
  real left `z/(1−z)`, real right `z/(1−z)`, rung `1−z`, sum `(1+z²)/(1−z)`; virtual `−z/(1−z)` per side. Largest deviation 2e-4 at `l_T = 1e5`.
- **Sum of all graphs** (part 3), smooth `f⁰`, closed forms in `ε` from the limit at `Re ε < 0`, `Z₂` term added by hand (its graphs are not PDF graphs, Q-TLEG):
  `ε · sum → [(1+z²)/(1−z)]₊ ⊗ f⁰` from both sides of `ε = 0` and along the imaginary axis; three `ξ`, differences ≤ 3e-4 at `|ε| = 1e-4`.
  A single real graph has a double pole, which cancels in the sum.
- Not checked: the finite part, a run of the Lean evaluator, `k² > 0`.

## 4. DIS side: fails for the real cut (B104)

Term `T_{T,x}`, real cut, gluon as hard loop. [GE.E14m] puts the blob at `(k̂⁺, k⁻_exact, k_T)` with `k̂⁺ = l⁺ + xP⁺`. The coordinate `ℓ_k⁺` only parametrizes
`k⁻ = l_T²/(2l⁺) + (k_T−l_T)²/(2K⁺) − q⁻`, `K⁺ = ℓ_k⁺ − xP⁺ − l⁺`. But [GE.15d] integrates `l_T, l⁺` first, at fixed `ℓ_k⁺`.

1. **Order.** At fixed `ℓ_k⁺` the blob cuts off large `l_T`, so the UV divergence moves to the outer integral, at `ℓ_k⁺ = xP⁺` (`1/l⁺ + 1/K⁺ = 0`). [S] at `k_T = 0`
   the inner integral is `∼ |ℓ_k⁺ − xP⁺|^{−1+ε}`: integrable for `Re ε > 0` only. For `ε < 0` the outer integral diverges, so its Bochner value is `0`.
   The limit of (E) is taken exactly there, so the term would be `0`, while its PDF partner is not. For `k_T ≠ 0` the same follows from Tonelli [P].
   At `ε = 0.2` and `0.1` the outer integral converges to the PDF-order value (0.1308 against 0.1308; 0.2251 and rising against 0.2260), so the integrand is right and only the order is wrong.
2. **Range.** [GE.E29b] takes breakpoints at `ℓ_k⁺`, the support is that of `k̂⁺`: `0 < l⁺ < (1−x)P⁺`. For `ℓ_k⁺ < xP⁺` only a small part of the support is
   inside the range (6 % in the sample of [S] 4c), for `ℓ_k⁺ > xP⁺` all of it. The virtual cut has the same defect (12 %), there only for `k⁻ < −q⁻`.
   This holds for every `ε`.

These are defects of the present definitions, independent of (E); `Re ε > 0` hid the first one behind the missing limit.

**Proposed third change** (needs approval, B104 option (A)), only for `.one` terms with `hardPlus = some k`; trees (`k = 0, 1`) keep their formulas:

| Definition | Old | New |
|---|---|---|
| coordinate of loop `k` in the `.one` branch | `(ℓ_k⁺, k_T)`, factor with `abs(∂k⁻/∂ℓ_k⁺)` | `(k⁻, k_T)`, factor `π θ(p̂⁻)/(abs α abs p̂⁻)` without slope, as [GE.E15m6] |
| `l⁺` integral of these terms | `endpointDR` between breakpoints | Lebesgue integral over all `l⁺`, at `Re ε < 0` |

With it the variables are `k⁻, k_T` outside and `l⁺, l_T` inside, the same as on the PDF side, and `l⁺ = k⁺ − ξP⁺` at `ξ = x`. Together with the pointwise identity
hard factor = vertex × Wilson propagator (4e-16, `b94_eikonal_momentum.py`) this gives content = Born × PDF for the real cut [P].
A real region term has no usable breakpoints: `k̂⁺ − l⁺` is fixed, so only the gluon line depends on `l⁺`. The upper end comes from the blob.
To be checked first: that nothing needs `endpointDR` at `Re ε < 0` (expected, since at `η > 0` the uncut lines are regular), for `T_{T}` and the nested terms.

## 5. All one-gluon region terms with (A) [S5]

Outer variables `(k⁻, k_T)`, inner `(l⁺, l_T)`, gluon as hard loop, `w = k̂⁺ − xP⁺`, `y = l⁻/q⁻`. Dirac traces with 4-dimensional numerators, at `η = 0`.
The convergence statements for `Re ε < 0` follow from the listed exponents [P]; no `ε`-dimensional numerators and no finite-`η` run.

| Term | Integrand | Value for `Re ε < 0`, `η → 0` | Meromorphic near 0 |
|---|---|---|---|
| `T_{T,x}` virtual, real; `T_{T,x,y}` rung | constant × PDF integrand at 40 random points (spread ≤ 7e-13) | Born × PDF | yes, `Re ε <` Hölder exponent of the blob |
| `T_{T}T_{T,x}` virtual, real; `T_{T}T_{T,x,y}` rung | `∝ 1/l_T²` at fixed `l⁺` (5e-16) | `0` | yes |
| `T_{T}` struck, virtual | `0` pointwise here; on-shell insertion, value [GE.15r] | `−½ δ₂ T₀Born` per `ctQuark` graph, self-energy `0` | yes |
| `T_{T}` struck, real | `h(y)/w`, exponents of `y → 0, 1`: 1, 0 | `∫dw w^{−1−ε} F(xP⁺+w) H(ε)` | yes, one pole from `w`, one from `y` at most |
| `T_{T}` interference | `h(w,y)/w`, exponents −1, 1 | same form | yes, double pole |
| `T_{T}` rung | `∝ w`, exponents −1, 0 | converges at `w → 0` | yes, one pole from `y` |
| `T_{T}` vertex | `a/l_T² + b/(l_T² + X(1−X)Q²)` (1e-15), exponents of `b`: −1, 2 | `Γ(ε) ∫dX b (X(1−X)Q²)^{−ε}` | yes |

- **4-d side.** `termEval`, `uvSub` and [R.15a.d1a] do not use the `.one` branch, so nothing changes. `b99_options_check.py` still gives struck `+1`, vertex sum `−1`
  (units `a`, `δ₂ = −a/ε`), i.e. `+½δ₂ T₀Born` per side for the struck line.
- **Exact DIS graphs** (no `hardPlus`) keep [GE.E29d], `endpointDR` between breakpoints. Their coordinates are the true momenta, so the breakpoints cover the
  support. Real cuts: `r_T²` × integrand is bounded at the final-state collinear point `l_T = yK_T + r_T` for all three graphs, and the soft end is integrable [S5].
  That is `∫d^{2−2ε}r/r²`, convergent for `Re ε < 0`. Virtual vertex: section 3 of `design-rapidity.md` (scalar integral). So (E) is enough for them [P].
- **Labellings** whose hard loop is not the gluon put the on-shell condition on the wrong line in `T_{T,x}` (B94 item 4). Still needed before [P4] at `k = 2`; not part of this change.
- Not covered: two target K gluons with a loop (order 3 and higher), `gaugeParam ≠ 1`, `k² > 0` (threshold singularities).

## 6. Definitions as implemented, and open work

| Definition | Old | New |
|---|---|---|
| [P0.d40], [P0.d41] `DR.IsLimCont`, `DR.limCont` | | new, `DimReg/LimitCont.lean`; [P0.d42] practical lemma, [P0.d42a] old = new, [P0.d42d] additivity: proved |
| [GE.E27g] `hardShape` | never the cut Wilson line | the cut Wilson line if the direction touches it and a target leg carries a loop momentum ([GE.E27g1]), else as before |
| [GE.E29k], [GE.E29l] | | new: [GE.E14m], [GE.E29] at given blob `k⁻`, no slope |
| [GE.E29m] `withHardDir` | | new: hard momentum along `c` at fixed target legs ([GE.E29q] proved) |
| [GE.E29n] `hardValueOne` | [GE.E29d] for every term | pinned loop / `hardPlus` / other terms: section 2, section 4 (A), [GE.E29d] |
| [GE.15d] `.one` | `limUnder` of `∫ hardValue` | `DR.limCont` of `∫ hardValueOne` |

The clause on target legs in [GE.E27g] keeps the target tadpole at order one at value `0` for an arbitrary functional `D`.

Open (TODO, no Lean statement yet):
- **Each `k = 2` graph value has a continuation** (hypothesis of [GE.15d1]). True by the closed forms of sections 3 and 5 at `Re ε < 0`; needs dominated convergence in `η` and the Hölder blob.
- **[GE.E29k] is the substitution `ℓ_k⁺ → k⁻` of [GE.E14m].** True because no other cut line contains loop `k` [GE.E14n], so only the slope factor is absorbed.
- **PDF values do not depend on the vertex labelling at `k = 2`.** True because the change of variables is unimodular (section 2) and `D.integral` is translation invariant.
- **Content = Born × PDF for `T_{T,x}`, `T_{T,x,y}`** (P4.h12, P4.h13). Pointwise ratio constant [S5]; needs both limits at `Re ε < 0` and the identity theorem.
- B94 item 4 (quark lines first in the routing).
