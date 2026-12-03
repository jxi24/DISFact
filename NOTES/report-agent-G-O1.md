# Agent G report: light-front one-loop check, O1 and R1 (checkpoint 1)

Status: REPORT for the project lead (2026-12-03). No Lean file is changed. Checkpoint 2
(`design-lightfront.md` §1–§3) waits for the lead's decision on the points in §7.

Scope (`design-dimreg-dis-class.md` §0): phase C, one loop (gPower ≤ 2), Feynman gauge.
- Target legs are on shell and collinear: `k = (k⁺, 0, 0_T)`, `k⁺ = ξP⁺`.
- `q = (q⁺, q⁻, 0_T)` with `q⁺ = −z k⁺`, `2zk⁺q⁻ = Q²`. So `z = x/ξ` is the partonic variable and
  `K := k + q = ((1 − z)k⁺, q⁻, 0_T)`, `ŝ = K² = Q²(1 − z)/z`.
- Conventions Q1: `v^± = (v⁰ ± v³)/√2`, `p² = 2p⁺p⁻ − p_T²`, `p̸ = γ⁺p⁻ + γ⁻p⁺ − γ_T·p_T`.
- Every propagator is `1/(p² + i0)`. `x := l⁺/k⁺` for virtual loops. `y := l⁺/K⁺` for real emission.
- `n := d − 2 = 2 − 2ε` is the transverse dimension.

Items reported here: **[LF.1]** one-loop residue formula and O1 criterion (§2), **[LF.2]** O1 per
graph (§3), **[LF.3]** R1 and instantaneous terms (§4), **[LF.4]** support and endpoint powers
(§5), **[LF.5]** phase-T preview (§6). These are report labels, not Lean declarations, so there
are no `PROGRESS.md` rows.

Check: the Dirac traces, residues, sphere kinematics and the instantaneous split below were
verified with a sympy script using explicit 4×4 γ matrices (d = 4 numerators). The
d-dimensional contraction identities change numerator coefficients by `O(ε)` terms, not the
`l⁻` degree or the endpoint powers. Where an argument uses `d`, it is given for general `d`.

## 1. Summary

1. **O1, phase C: outcome (i).** No light-front energy denominator of a one-loop phase-C graph
   vanishes at a real non-pinch point. Every residue-evaluated denominator is
   `±A(l_T² + μ − i0)` with `A > 0` and **`μ = B/A ≥ 0`**, so the section-0 conjecture `B ≥ 0` is
   **confirmed**. `μ = 0` occurs only for the collinear pinch at `l_T = 0` (massless external
   leg). In the real-emission graphs every uncut propagator is evaluated on the E2 sphere. There
   it is `≤ 0` (t and u channels) or the constant `ŝ > 0`, and it vanishes only at the endpoints
   `y ∈ {0, 1}` or `z = 1`.
   - Consequence for E1: in phase C the `i0` limit is trivial. Every complex mass is
     `μ ≥ 0`, so E1(b) has nothing to do at one loop in phase C. The vertex's transverse
     integrands are sums of propagator products with real `M² ≥ 0` at `r = 0`, which the current
     admissible class already contains.
2. **O1, phase T (preview, §6): outcome (ii) for `disIntegrand`.** The criterion of §2 shows
   that a ring zero (`μ < 0`) appears exactly when an external invariant `Δ²` of the loop is
   timelike. H3 allows target legs with `k² > 0`, so the vertex and target-leg self-energy have
   non-pinch ring zeros in the real-target 4-dimensional integrand. Option (a) of
   `design-lightfront.md` §4 does not remove them, because they are initial-state (target-side)
   intermediate states and no other DIS cut of the same forward graph contains them. **Lead
   decision needed** before the H4/H5 integrand is put in light-front form (§7, item 1).
3. **R1.** In phase C the only numerators whose `l⁻` integrand decays like `1/l⁻` are the quark
   self-energies on on-shell external legs. In the vertex graph the `(l⁻)²` numerator term
   is proportional to `K⁺`, which is `0` in phase C (it is `≠ 0` in phase T). The split
   `p̸ = p̸_on + γ⁺p²/(2p⁺)` handles every case. Each term then either decays like `|l⁻|^{−2}`
   (G.35b applies) or is an **instantaneous term with one denominator and an `l⁻`- and
   `l_T`-independent numerator**. That term is still `1/l⁻` in `l⁻`, so the split does not make it
   absolutely convergent. Its value is **0** for massless lines, both pointwise in `l⁺` (scaleless
   in `(l⁻, l_T)`) and covariantly (zero-mode coefficient = massless tadpole = 0). Proposal: define
   it as 0 (§4.3, §7 item 2).
4. **Light-front support and endpoints (§5).** Every graph has `l⁺` support in a bounded interval
   (or `l⁺` is fixed). After the transverse integral the endpoint behaviours are
   `x^{−1−ε}` (vertex, soft), `(1 − y)^{−1−ε}` and `y^{−1−ε}` (initial-state collinear),
   `(1 − z)^{−1−ε}` (soft, real), and integrable powers otherwise. This is the class that E2(b)
   handles. The PDF graphs are scaleless at every `l⁺`.
5. **Two design points for checkpoint 2 (§7 items 3, 4):** the cut-line rule "δ⁺ fixes `k⁻`
   with `k⁺ > 0`" degenerates for the struck quark of the Born and virtual graphs (`K⁺ = 0` in
   phase C). And phase C needs an LSZ convention for self-energy and counterterm insertions on
   on-shell external lines and on the cut line (new question Q-G1).

## 2. [LF.1] One-loop residue formula and the O1 criterion

Write the lines of a one-loop graph as `l + r_i`, with `x_i := l⁺ + r_i⁺`. Then
`D_i = 2x_i(l⁻ + r_i⁻) − (l_T + r_{iT})² + i0`. The `l⁻` pole of line `i` lies in the lower half
plane if `x_i > 0` and in the upper half plane if `x_i < 0`. If all `x_i` have the same sign the
integral is 0 (support property). Otherwise close the contour on the side of some line `j` and
evaluate the other denominators at its pole. With `Δ := r_i − r_j` (the external momentum entering
between lines `j` and `i`, so `Δ⁺ = x_i − x_j`):

  `D_i |_(pole j) = α_ij (|l_T − c_ij|² + μ_ij − i0)`, with
  `α_ij = (x_i − x_j)/x_j` and `μ_ij = x_i x_j Δ² / (Δ⁺)²`.

- The shift `c_ij` is 0 in phase C (all `r_{iT} = 0`). In phase T it is fixed by a transverse
  Galilean boost; `Δ²` is the full invariant.
- **The `i0` always enters as `μ − i0`, whichever sign `α_ij` has.** This is the lower-half-plane
  prescription of E1(a)/(b), with `A = |α_ij|` and `B = μ_ij A`. Derivation (phase C): at the
  pole, `l⁻_j = −r_j⁻ + (l_T² − i0)/(2x_j)`, so
  `D_i = (x_i/x_j)(l_T² − i0) + 2x_iΔ⁻ − l_T² + i0 = α l_T² + 2x_iΔ⁻ − iα·0 = α(l_T² + μ − i0)`,
  with `μ = 2x_ix_jΔ⁻/(x_i − x_j) = x_ix_jΔ²/(Δ⁺)²`. The `i0` scales with `α`, so
  `D_i = −|α|(l_T² + μ − i0)` for `α < 0` as well. The vertex values below were checked
  symbolically.
- If `x_i = x_j` (lines differing by a momentum with zero plus component), `D_i |_(pole j)` does
  not depend on `l_T` and equals `2x_iΔ⁻`. This happens only if one closes on a side with more
  than one pole; it is avoided by closing on the lone-pole side.

**O1 criterion.** Close on the side where line `j` is the only pole. This is always possible for
bubbles and triangles: three poles split 1 + 2. Then `x_j` has the opposite sign to every other
`x_i`, so `x_i x_j < 0` and

  `sign μ_ij = − sign Δ_ij²`.

So a residue-evaluated denominator vanishes at a real `l_T ≠ c` (a ring, not a pinch) exactly
when the external invariant `Δ_ij²` is **timelike**. `μ = 0` (`Δ² = 0`, lightlike external leg)
is the collinear pinch at `l_T = c`. Physically, `μ < 0` is a two-body intermediate state that
can go on shell (normal threshold of a sub-channel). It is not pinched in `l_T`, because the
gradient of `|l_T − c|²` does not vanish on the ring.

## 3. [LF.2] O1 graph by graph (phase C)

The phase-C external invariants at one loop are `k² = 0`, `q² = −Q²`, and `K² = 0` (virtual
graphs, by the cut) or `K² = ŝ > 0` (real graphs, but there `K` never enters a loop).

### 3.1 DIS, quark target

**D0 Born.** No loop. The cut line `K` has no loop momentum through it: `δ⁺(K²) =
δ(1 − z)/(2k⁺q⁻)`. This is a distribution in `z`, not a `k⁻` fixing (§7 item 3).

**D1 Virtual vertex** (left of the cut; the right one is its complex conjugate). Lines: gluon `l`,
quark `k − l`, quark `K − l`. Cut kinematics force `z = 1`, so `K = (0, q⁻, 0_T)`.
- `D_g = 2l⁺l⁻ − l_T²`, `D_{k−l} = −2(k⁺ − l⁺)l⁻ − l_T²`,
  `D_{K−l} = 2l⁺l⁻ − 2l⁺q⁻ − l_T²` (all `+ i0`).
- Plus fractions: `x_g = l⁺`, `x_{k−l} = l⁺ − k⁺`, `x_{K−l} = l⁺`. Support `0 < l⁺ < k⁺`.
- Close in the **upper** half plane: only the `k − l` pole, at `l⁻ = −l_T²/(2(k⁺ − l⁺))`. There:
  - `D_g = −l_T²/(1 − x)`: `A = 1/(1 − x)`, **`B = 0`** (`Δ = k`, `Δ² = 0`: collinear pinch at `l_T = 0`);
  - `D_{K−l} = −(l_T² + x(1 − x)Q²)/(1 − x)`: **`B = xQ² > 0`**, `μ = x(1 − x)Q²`
    (`Δ = −q`, spacelike).
- The lower-contour form (gluon and `K − l` poles) gives `D_{k−l} = −l_T²/x`,
  `D_{K−l} = −xQ²` and `D_g = xQ²`, `D_{k−l} = −(1 − x)Q² − l_T²/x`. It has an `l_T`-independent
  denominator (the `x_i = x_j` case of §2) and sums to the same result. Use the upper form.
- Verdict: **`B ≥ 0`, no non-pinch zero.**
- Traced numerator (Feynman gauge, `−g_{ρσ}` projection, d = 4), at the residue and averaged over
  the direction of `l_T`: `N = 8Q²(l_T² + (1 − x)Q²)`. The `P_ρP_σ` projection vanishes
  identically (`P̸ ∝ k̸`, `k̸k̸ = 0`), so the virtual graph contributes only to `F₂`.

**D2 Self-energies on the on-shell legs `k` or `K`** (bubble with `p² = 0`, `p_T = 0`). Support
`0 < l⁺ < p⁺`. One residue; the other denominator is `α(l_T² − i0)`: `Δ = p`, `Δ² = 0`, so
**`μ = 0`**.
The transverse integral is scaleless at every `l⁺`. No non-pinch zero. (How these graphs enter at
all needs an LSZ convention: §7 item 4.)

**D3 Real emission `γ*q → qg`** (four cut graphs: ISR², FSR², two interferences). Gluon `l`,
final quark `p = K − l`.
- `δ⁺(l²)`: `l⁻ = l_T²/(2l⁺)`, `l⁺ > 0`. `δ⁺(p²)`: `p² = −(K⁺/l⁺)l_T² + 2(K⁺ − l⁺)K⁻`. This is the
  cut line, so its `B < 0` is intended: the sphere `l_T² = a = ŝ y(1 − y)` (E2(a)).
- Uncut propagators:
  - `t = (k − l)² = −(k⁺/l⁺) l_T²` (`B = 0`), which is `−Q²(1 − y)/z` on the sphere;
  - `ŝ = K²`: no `l_T` dependence (`A = 0`), constant `Q²(1 − z)/z > 0` for `z < 1`.
- Verdict: no zero inside `0 < y < 1`, `0 < z < 1`. `t = 0` only at `y = 1`
  (initial-state collinear), `ŝ = 0` only at `z = 1` (soft and final-state).
- Traces (`−g` projection, `−g` gluon polarization sum, d = 4, up to normalization):
  ISR² `= 8(1 − z)/(1 − y)`, FSR² `= 8(1 − y)/(1 − z)`, interference `= 16yz/((1 − y)(1 − z))`.

**D4 Real emission `γ*g → qq̄`** (four cut graphs). Quark `l`, antiquark `p = K − l`.
- Uncut propagators: `(k − l)² = −(k⁺/l⁺) l_T²` (`B = 0`), equal to `−Q²(1 − y)/z` on the sphere;
  `(l − q)²`.
- Before the second delta, `(l − q)² = z l_T²/(y(1 − z)) − Q²(1 − y + y/z)` has **`B < 0`**. But
  its zero ring lies strictly outside the sphere: ring radius² − `a` = `Q²y²(1 − z)/z² > 0`. So it
  is never reached. On the sphere it equals `−Q²y/z`, which vanishes only at `y = 0`.
- Traces: `|t|² = 8(1 − y)/y`, `|u|² = 8y/(1 − y)`, interference `= 16z(1 − z)/(y(1 − y))`.
- Verdict: no zero inside.

**D5 Counterterm graphs.** Tree graphs. The vertex counterterm has Born kinematics.
Counterterms on external legs: §7 item 4.

### 3.2 PDF graphs (quark in quark, quark in gluon; Q7 rules)

These are the ones that multiply `C⁽⁰⁾`. `g/q` and `g/g` enter `F₂` at this order only through
`C_g⁽⁰⁾ = 0` and are not analysed here. Parent parton `p = (p⁺, 0, 0_T)`, Wilson direction
`n = (0, 1, 0_T)`, so `n̸ = γ⁺` and `n·l = l⁺`.

- **W1 Real gluon, quark–quark** (`|ψ-emission|²`). The operator fixes `l⁺ = (1 − ξ)p⁺`;
  `δ⁺(l²)` fixes `l⁻`. `(p − l)² = −l_T²/(1 − ξ)` (`B = 0`). The transverse integral
  `∫ dⁿl_T (l_T²)^m/(l_T²)²` is scaleless, so the graph is 0 for every `ξ < 1`.
- **W2 Real gluon, Wilson line – quark** (both orders). Same, times the eikonal
  `1/((1 − ξ)p⁺ ± i0)`. That eikonal vanishes only at `ξ = 1`, the edge of the support. It is
  scaleless, so 0.
- **W3 Virtual Wilson-line vertex** (gluon between the quark and the Wilson line, on one side).
  `δ(1 − ξ)` times a loop with `D_g`, `D_{p−l}` and the `l⁻`-independent eikonal `1/(l⁺ + i0)`.
  Support `0 < l⁺ < p⁺`. One residue, `Δ = p`, `μ = 0`. The transverse integral is scaleless, so
  the graph is 0 at every `l⁺`. In the order `l⁻ → l_T → l⁺` the unregulated `l⁺ → 0` eikonal
  endpoint (R2) multiplies 0.
- **W4 Wilson-line self-energy.** Proportional to `n² = 0`, so identically 0 in Feynman gauge.
- **W5 Quark self-energies on external legs, counterterms.** As D2 and D5.
- **`q/g` real** (`g → q q̄`, quark into the operator). `l⁺` fixed, `(p − l)² ∝ −l_T²`
  (`B = 0`), scaleless.

Verdict: no non-pinch zero. Every phase-C one-loop PDF graph is 0 at each fixed `ξ < 1` (and at
each `l⁺` in the virtual graphs). This agrees with `design-dimreg-dis-class.md` §5 R2 (phase C).

## 4. [LF.3] R1: numerators decaying like 1/l⁻, and the instantaneous terms

### 4.1 Classification (count of `l⁻` degrees: numerator vs. denominators, at `l⁺` off the support endpoints)

| Graph | denominators | numerator degree in `l⁻` | decay | R1? |
|---|---|---|---|---|
| D1 vertex, phase C | 3 | 1: the `(l⁻)²` coefficient is `∝ K⁺ = 0` (below) | `|l⁻|^{−2}` | no |
| D1 vertex, phase T (`K⁺ ≠ 0`) | 3 | 2 | `1/l⁻` | **yes** |
| D2 quark self-energy on a leg `p` | 2 | 1: `γ^μγ⁺γ_μ l⁻ = −(d − 2)γ⁺ l⁻` | `1/l⁻` | **yes** |
| W3 Wilson-line vertex | 2 | 0: `γ⁺(p̸ − l̸)γ⁺ = 2(p⁺ − l⁺)γ⁺` | `|l⁻|^{−2}` | no |
| D3, D4, W1, W2, q/g real | — (`l⁻` fixed by `δ⁺`) | — | — | no |
| W4, counterterms | — | — | — | no |

Why the vertex is safe in phase C: the `(l⁻)²` term of `γ^μ(K̸ − l̸)γ^ρ(k̸ − l̸)γ_μ` is
`γ^μγ⁺γ^ργ⁺γ_μ = 2g^{ρ+}γ^μγ⁺γ_μ = −2(d − 2)g^{ρ+}γ⁺`, for any `d`. In the cut graph it stands
directly to the right of the cut-line numerator `K̸` (the trace is `Tr[k̸ Γ_R K̸ Γ_L]`). With
`K⁺ = K_T = 0`, `K̸ = K⁻γ⁺` and `γ⁺γ⁺ = 0`. Symbolic check: for general `K⁺` the `(l⁻)²`
coefficient of the `−g`-projected trace is `32K⁺k⁺` (d = 4). It is 0 at `K⁺ = 0`.

### 4.2 The split

For every quark line, `p̸ = p̸_on + γ⁺ p²/(2p⁺)` with `p_on = (p⁺, p_T²/(2p⁺), p_T)` (verified as a
matrix identity). `p̸_on` does not depend on `p⁻`.
- **D2** (`Σ(p)`, numerator `γ^μ(p̸ − l̸)γ_μ`):
  - on-shell term: `l⁻`-independent numerator over 2 denominators, decays like `|l⁻|^{−2}`;
  - **instantaneous term**: `I_Σ = −(d − 2) γ⁺/(2(p⁺ − l⁺)) · 1/(l² + i0)`.
- **D1 in phase T**: on⊗on, on⊗inst and inst⊗on all have `l⁻`-independent numerators over at
  least 2 denominators, so they decay like `|l⁻|^{−2}`. **Instantaneous term**:
  `I_V = γ^μγ⁺γ^ργ⁺γ_μ / (4(k⁺ − l⁺)(K⁺ − l⁺)) · 1/(l² + i0)
       = −2(d − 2) g^{ρ+} γ⁺ / (4(k⁺ − l⁺)(K⁺ − l⁺)) · 1/(l² + i0)`.
- The gluon numerator `−g^{μν}` (Feynman gauge) has no `l` dependence, so no gluon split is
  needed at this order.

### 4.3 The instantaneous terms are not handled by residues: proposal, value 0

Every instantaneous term at one loop has the form
`F(l⁺) · 1/(2x(l⁻ + r⁻) − (l_T + r_T)² − m² + i0)`, with a single denominator and a numerator
`F(l⁺)` that depends on neither `l⁻` nor `l_T`. **Its `l⁻` integral still decays only like
`1/l⁻`**, so G.35b does not apply, and the split alone does not settle R1. Facts:
- **Pointwise in `l⁺` (`l⁺ ∉ {0, −r⁺}`):** shift `l⁻` and `l_T`; the `(l⁻, l_T)` integral is
  `∫ du dⁿv 1/(2xu − v² + i0)`. It is scaleless, so its value is 0 in any homogeneous
  regularization, but it is not absolutely convergent in `l⁻` for any `d`.
- **Covariantly:** `J[F] := ∫ dᵈl F(l⁺)/((l + r)² − m² + i0)`. Boost invariance gives
  `J[F(λ·)] = J[F]`, so `J[F] = F(−r⁺) · ∫ dᵈl 1/(l² − m² + i0)` (Yan's zero mode, concentrated
  at `l⁺ = −r⁺`). For `m = 0` this is the massless tadpole, which is **0** in dim reg.
- At one loop all lines are massless, so `m = 0` in every instantaneous term (`I_Σ`, `I_V`).

**Proposal:** define every one-loop instantaneous term to be 0 in `disGraphValue` (G.34).
- This matches the covariant dim-reg value, so agreement lemma (c) of §2 survives. It needs a
  small lemma: the boost argument above, for `F` with at most the poles shown.
- In `disIntegrand` (G.35, 4-dimensional) the same term is a pure UV, scale-free quantity
  (quadratically divergent at d = 4). Its treatment depends on how G.35's integrand-level UV
  subtraction is defined (still open, B12). **Lead decision** (§7 item 2).
- In phase C the only instantaneous terms come from self-energies on on-shell external lines,
  which are scaleless as a whole (D2). So once the LSZ convention (§7 item 4) is fixed, phase C
  needs no instantaneous term at all.

## 5. [LF.4] Light-front support in `l⁺` and endpoint behaviour after the transverse integral

Notation: `c_ε` stands for ε-dependent constants (Γ functions); `n = 2 − 2ε`.

| Graph | `l⁺` support | `l⁺`-integrand after `∫ dⁿl_T` (powers only) |
|---|---|---|
| D1 vertex | `0 < x < 1` | `Q^{−2ε}[c_ε Γ(ε) x^{−ε}(1 − x)^{1−ε} + c_ε' Γ(−ε) x^{−1−ε}(1 − x)^{1−ε}]` |
| D2 self-energies | `0 < l⁺ < p⁺` | 0 (scaleless at each `l⁺`) |
| D3 `γ*q → qg` | `0 < y < 1` (`l⁺ < K⁺ = (1 − z)k⁺`), `0 < z < 1` | `(ŝ)^{−ε}(y(1 − y))^{−ε} ×` traces above: `(1 − y)^{−1−ε}` (ISR², interf.), `(1 − z)^{−1−ε}` (FSR², interf.), regular at `y → 0` |
| D4 `γ*g → qq̄` | `0 < y < 1`, `0 < z < 1` | `y^{−1−ε}` and `(1 − y)^{−1−ε}`; `(1 − z)^{−ε}` only (no soft pole) |
| W1, W2, q/g real | `l⁺ = (1 − ξ)p⁺` fixed | 0 (scaleless) |
| W3 Wilson vertex | `0 < l⁺ < p⁺` | 0 (scaleless); the eikonal `1/l⁺` endpoint multiplies 0 |

Details:
- **D1.** Integrand at the residue: `−πi (1 − x) N / (k⁺ l_T²(l_T² + Δ))` with
  `Δ = x(1 − x)Q²` and `N = 8Q²(l_T² + (1 − x)Q²)`. So it splits into
  `8Q²[1/(l_T² + Δ) + (1 − x)Q²/(l_T²(l_T² + Δ))]`.
  - Each piece is a propagator product with real `M² ≥ 0` at `r = 0`, in the current admissible
    class.
  - The first piece is UV divergent (`Γ(ε)`). The second is IR (collinear) divergent (`Γ(−ε)`).
  - Endpoints: `x → 0` (soft gluon) gives `x^{−1−ε}`, which needs the `ε`-continuation of E2(b)
    (convergent for `Re ε < 0`); its product with `Γ(−ε)` gives the `1/ε²`. `x → 1` gives
    `(1 − x)^{1−ε}`, which is integrable.
  - The radial integrand behaves like `v^{s−3}` at both `0` and `∞` (with `s = n`). There is no
    common strip for the unsubtracted integral, but each of the two pieces has its own strip, so
    the existing IR/UV expansion machinery (`irPart`/`uvPart`) applies.
- **D3.** Phase-space measure (E2(a), `r = 0`):
  `dl⁺/(2l⁺) · (l⁺/K⁺) · (Ω_n/2) a^{−ε} = (dy/2)(Ω_n/2) ŝ^{−ε}(y(1 − y))^{−ε}`, flat in `y`.
  `ŝ^{−ε} ∝ (1 − z)^{−ε}`, so the soft singularity is `(1 − z)^{−1−ε}`: a distribution in `z`
  (`CoeffFn`), not an `l⁺` endpoint. The double-soft corner is in the interference:
  `yz/((1 − y)(1 − z)) · (y(1 − y))^{−ε}(1 − z)^{−ε}`.
- **G.35b hypotheses** (simple poles, `|l⁻|^{−2}` decay) hold for `l⁺` off the support endpoints.
  At `l⁺ ∈ {0, k⁺}` an `l⁻` coefficient vanishes and the degree drops. This is a null set, so the
  lemma is applied pointwise in `l⁺` a.e.

## 6. [LF.5] Phase-T preview (not analysed in detail; affects the O1 decision)

The O1 question in `design-lightfront.md` §4 concerns `disIntegrand` (H4/H5), which is the
real-target integrand. Section 2 applies there with the full invariants:
- **Timelike target legs.** H3 constrains `T.amp` only by support and decay in
  `|k⁻|P⁺ + k_T²`, so legs with `k² > 0` are allowed. For the vertex and the target-leg
  self-energy, the pair (gluon `l`, quark `k − l`) has `Δ = k`. When `k² > 0`,
  `μ = −x(1 − x)k² < 0`, a ring zero at `|l_T − xk_T|² = x(1 − x)k²`.
  - The ring is not pinched. Across it the integrand behaves like `1/t`, which is **not
    absolutely integrable**. So `disIntegrand` is a distribution there, and pointwise H4/H5
    bounds cannot give `L¹`.
  - The same happens for real-emission propagators `(k − l)²` adjacent to a timelike leg.
- **Option (a) of §4 does not cancel these.** The zero is an on-shell intermediate state between
  the target and the photon vertex. The other cuts of the same forward graph that would contain
  it put both currents on one side, so they are not DIS cuts. Unitarity cancels final-state
  zeros, not these.
- **Multi-leg blobs.** In the 4-leg graphs at gPower 2, a hard propagator `(k₁ + q)²` equals
  `−Q²ξ₂/x` (collinear legs, after the cut). It vanishes at `k₂⁺ = 0`, inside the leg support
  `|k₂⁺| ≤ P⁺`. This is the eikonal (gluonic) pole. Its `i0` is the Wilson-line direction.
  Likewise the Wilson-line eikonals `1/(k⁺ − ξP⁺ ± i0)` of real-target PDF graphs are interior
  (R2).
- **H3 regularity.** All of these are integrated against `T.amp`. H3 gives decay bounds but no
  continuity or Hölder bound, so `∫ T.amp/(f + i0)` need not exist. If option (b) (`i0 = η > 0`,
  H4/H5 uniform in `η`) is chosen, the `η → 0` limit will need some regularity of `T.amp` near
  these surfaces. This is related to R3 (parked). It is flagged, not proposed.

Conclusion: phase C is outcome (i). For the real-target `disIntegrand`, outcome (ii) occurs at one
loop, and option (a) alone is not enough.

**Consequence (project lead's review, 2026-12-03):** H4/H5 quantify over every `T` that satisfies H3,
including targets with timelike legs, so as stated they are false for such `T`, and P5.1 is vacuous
until this is resolved. The options to decide before P5.1 counts as done are in `NOTES/blockers.md`
B15.

## 7. Decisions and questions for the project lead

**DECIDED (project lead, 2026-12-03): the recommendations below are adopted.**
1. Phase C first; the phase-T choice is deferred (B15 stays open, "phase T").
2. Q-G2 adopted: instantaneous terms are 0 in `disGraphValue`; their role in `disIntegrand` stays
   tied to B12.
3. Cut-line rule adopted; `design-lightfront.md` §2 amended.
4. Q-G1: the standard LSZ convention (amputated external self-energies, `−½ δ₂^{MS-bar}` per
   massless on-shell leg); recorded in `NOTES/questions.md`.

The original questions follow.

1. **O1 for `disIntegrand` (phase T).** Outcome (ii) occurs (§6). Choose between:
   - (b) keep `i0 = η > 0` in the 4-dimensional integrand, with H4/H5 uniform in `η` and the limit
     taken last, as in E1(b). This is the natural match to E1, and the residue formula of §2 gives
     the `η` dependence explicitly (`μ − iη/A`). Or
   - restrict checkpoint 2's light-front `disIntegrand` to phase C first (where (i) holds) and
     decide (b) when phase T starts.

   Recommendation: the second, since phase T is parked. The checkpoint-2 type change (G.31,
   G.31a, G.35b) does not depend on the choice.
2. **Instantaneous terms (R1).** Approve defining them as 0 in `disGraphValue` (§4.3), with the
   boost-invariance lemma for agreement (c). For `disIntegrand`, say how they enter the
   integrand-level UV subtraction (B12). In phase C they do not arise once item 4 is settled.
3. **Cut-line kinematics (design-lightfront §2) for checkpoint 2.** "δ⁺ fixes `k⁻ = k_T²/(2k⁺)`,
   `k⁺ > 0`" fails for the struck quark `K` of the Born and virtual graphs:
   - in phase C, `K⁺ = 0` on the support, `K` carries no loop momentum, and `δ⁺(K²)` is
     `δ(1 − z)/(2k⁺q⁻)`, a `CoeffFn` term;
   - in phase T, `K⁻ ≈ q⁻` is large and `K⁺ = K_T²/(2K⁻)` small, so the `(K⁺, K_T)` chart puts
     the support at `K⁺ → 0` with Jacobian `1/(2K⁺)`.

   Proposal: let the rule solve `δ⁺` for whichever light-front component is not a coordinate. For
   the handbag it fixes the target-leg `k⁺` (`k⁺ = xP⁺ + O(k_T²/q⁻)`, the usual hard-scattering
   fixing), and a cut line with no loop momentum contributes the `δ(1 − z)` distribution. This
   changes the text of §2, not an approved Lean definition.
4. **LSZ convention for phase C (new question Q-G1 in `NOTES/questions.md`).** Self-energy and
   counterterm insertions on on-shell external partonic lines, and on the cut line next to the
   cut, give `1/(p² + i0)` at `p² = 0` (times `δ⁺(p²)` on the cut line). These are ill-defined
   pointwise. The standard massless MS-bar treatment: amputate, use the residue factor (scaleless
   loop = 0 in dim reg), and keep half the field counterterm per external line. G.37 needs the
   project's convention before `partonicDISValue` is written.
5. **Scope note.** The multi-leg (K-gluon) graphs and the `g/q`, `g/g` PDF graphs are not analysed
   here: the first belong to phase T and the Ward-identity work, the second do not enter `F₂` at
   this order.
