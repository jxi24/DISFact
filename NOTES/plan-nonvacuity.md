# [P5.V] non-vacuity of the one-loop theorem: corrected statement and route (#271)

2026-12-29, on `main` 4a7196c. Marks: **[L]** read off or proved in Lean, **[P]** paper, **[N]** numerical. No Lean source was changed.
Items marked **[L, scratch]** were compiled with no `sorry` (axioms `propext`, `Classical.choice`, `Quot.sound`) in untracked files; they are not in the library.
Earlier notes: `study-witness-dimreg.md` (study C), `witness-graph-remainder.md` (#343), `blockers/B135.md`, `B138.md`.

**Decided (project lead, 2026-12-29):** all recommendations of section 8. [P5.V] is corrected in `Main.lean`, (I) is [P5.V.1] in
`Assembly/NonVacuity.lean`, [R.15c.3] is withdrawn.

**Status (2026-12-30): (I) = [P5.V.1] is proved**, `oneLoop_graphRemainder_hypotheses_nonvacuous` in `Assembly/NonVacuityProof.lean`, in 19 agent runs. Sections 6.L and 6.X
describe the proof. (II) = [P5.V], with H4 and H5, is open; the proof gives limits and bounds of the summed cuts, not the absolute integrals of H5.

## Summary
1. [P5.V] needs two repairs: a charge hypothesis, and a witness that vanishes at `k⁺ = P⁺`. The witness is not part of the statement.
2. Recommended witness: the present one times `(1 − k⁺/P⁺)` per leg, so `f⁰ ∝ (1 − ξ)²`. H3 and a nonzero density are already checked [L, scratch].
3. First target: non-vacuity of [P5.S.5] (H3, H1, `GraphRemainderSuppressed`). About **34–50 runs**, against 60–81 for H4 and H5.
4. Since [P4] is proved, `dis_finite` at `k = 2` follows from `pdf_finite` and a limit of the summed remainder, at every `Q > 0` [L, scratch]. It is no longer a separate calculation.
5. The scheme cannot have the QCD `Z_gq` today (B138). The docstring of [P5.V] ("one-loop QCD pole coefficients") is wrong on this point.

## 1. The problems of the statement
**Problem 1, charges: confirmed.** `QCDTheory.charge` has no condition [L]. A graph with `g_s` power 0 has two current vertices, each with the factor `i e Q_f` (`lineRule`) [L], and no
counterterm. So `F ren T 0 = 0` for every `T` if all charges are 0, against the last clause [P]. If only `Q_f = 0`, another flavour in `T` could still give `F ≠ 0`, but not with a one-flavour witness.
Hence the hypothesis `th.charge f ≠ 0`: sufficient, and natural for a statement about flavour `f`.

**Problem 2, `ξ = 1`: confirmed.** `pdf_finite` includes `ξ = 1` [L]. There the real graphs need `k⁺ = P⁺ + l⁺ > P⁺` and give 0. The virtual Wilson graphs give
`−2B(2−ε, −ε) Γ(ε) ⟨V^{−ε}⟩ f⁰(1) = 2f⁰(1)/ε² + …`, with `V = −k²`. `conv Z¹ f⁰` at 1 is the `δ` part times `f⁰(1)`, a single pole [P]. So the clause fails if `f⁰(1) ≠ 0`.

| `f⁰` [N], `scripts/edge_witness_pdf.py` | `ε² ×` bare at `ξ = 1`, `ε = ∓1e-3` | `ε ×` bare at 0.3, 0.9, 0.999, 1 |
|---|---|---|
| constant, nonzero at 1 (present) | 2.0013, 1.9987 | 1.291, −3.100, −12.32, diverges |
| constant, 0 at 1 (B135) | 0, 0 | 1.291, −3.100, −12.32, 0 |
| `(1 − ξ)²` (proposed) | 0, 0 | −0.351, −0.060, −0.00002, 0 |

**Problem 3 ([R.15c.3], gluon pairs)** does not touch [P5.V]: the witness has no gluon legs [L]. As a statement about general targets it is unchanged: dim-reg value 0 by scope, 4-d remainder not 0 [P].

**Further points checked**

| Point | Result |
|---|---|
| order of quantifiers | [P5.V] lets `ren` depend on `f`. The theorem fixes `ren`, then `C`, then all `T`. One scheme serves every `f`, so the stronger order `∃ ren, ∀ f` costs nothing. Adopted below |
| gluon row of `Z¹` | The bare gluon PDF at `k = 2` is 0 for every target [L, scratch]. H1 then says that `(S_ε/ε) Σ_b (P_gb ⊗ f⁰_b)(ξ)` has a limit [L, scratch]. So `P_gq = C_F(1+(1−z)²)/z` is excluded for a quark target with `f⁰ ≥ 0`, `f⁰ ≠ 0` [P]. Known: B138. The witness scheme must use `quarkBlockKernel` [H2.d7], which is `Valid` [L] |
| the same after #288 | When the gluon PDF is evaluated and H2 fixes `Z_gq` (step N7 of `design-gluon-pdf.md`), the scheme changes and [P5.V] also needs the `P_gq` pole of the quark target (step N8, about 2.5 runs) |
| `nf = 0` | true without content: there is no `f` |
| density clause | `treeQuarkDensity f k ≠ 0` at one point `k` is weak (it could hold on a null set only). The clause `F ≠ 0` excludes that. Keep both |
| `gluon_zero` | The amplitude is 0 on every leg list with a gluon, and for the quark pair `S = ∅` remains; proved for the present and the proposed witness [L; L, scratch] |
| H2 with the pole coefficients | `c = −C_F` on `ctQuark f 1` and `ctCurrent f 1` for all `f`: `oneLoop_valid` and `quarkSelfEnergy_finite` apply [L] |
| nontrivial at `k = 2` | The statement asks `F ≠ 0` at `k = 0` only. `F ≠ 0` at `k = 2` should follow from [P5.S.5] through `P_qq ⊗ f⁰ · ln Q²` [P]. A separate corollary (1–2 runs), not part of [P5.V] |

## 2. The witness
Present: `γ⁻ δ_cc' ψ(k⁻)² e^{−2(|k⁻|+k_T²)}` on `0 < k⁺ ≤ 1`, `ψ(u) = min(1, max(0, −u))`, `P⁺ = m = 1`.

| | (a) value 0 at `k⁺ = P⁺` only | **(b) factor `ψ(k⁺ − 1) = 1 − k⁺` per leg** | (c) smooth, support in `0 < A ≤ ξ ≤ B < 1` |
|---|---|---|---|
| H1 at `ξ = 1` | yes [P, N] | yes [P, N] | yes [P] |
| H3 | weight is not Lipschitz, needs the interior margin | same proof as for `ψ(k⁻)`: H3 compiled [L, scratch] | new bump function |
| jump at the edge | stays: three `WitnessStruckEdge*` files, separate edge terms in every family | none: one Lipschitz bound on all of `k⁺ > 0` | none |
| real cuts at fixed `(k⁻, k_T)` | `∫ K^{2(−1−ε)}` | the same times a polynomial of degree 2, since `k⁺` is linear in `K²`: still elementary [P] | not elementary |
| proved struck-line lemmas | apply with `M = 0` | `hL` takes any `M` [L]; use the Lipschitz constant | same as (b) |
| a referee | PDF constant up to `ξ = 1` | valence-like PDF `(1 − ξ)²` | looks chosen for the proof |

**Recommended: (b).** Its density is `(1 − k⁺)²` times the present one, and is not 0 at `(1/2, −1, 0_T)` [L, scratch]. (a) also works: the objection to (a) in B136 concerns the evaluator before B136 (A).
The ramp in `k⁻` is needed: exact real cuts contain `T` as a function of `l_T²` through `k⁻`, and the radial functional gives 0 on a discontinuous slice [L]. Kinks at finite `l_T` are allowed.

**Other choices that cut work, already in use:** only `γ⁻` (small and `k_T` components absent), colour singlet, only the list (quark left, antiquark right), so no cat's ears, no target gluons,
no antiquark flow. These are special. Say so in the docstring: the result shows that the hypotheses are consistent, not that they hold for realistic targets. A fully `k_T`-integrated or `k⁻`-independent target is not possible (H3 `decay`).

## 3. Statements (compiled with `sorry`) [L, scratch]
**(I) First target.** New, next to [P5.S.5]; no approved statement changes.
```lean
theorem oneLoop_graphRemainder_hypotheses_nonvacuous (th : QCDTheory) (hξ : th.gaugeParam = 1) :
    ∃ ren : MSbarScheme th radialDimReg, ren.Valid ∧ -- H2
    ∀ f : Fin th.nf, th.charge f ≠ 0 →
    ∃ T : TargetSubgraph th.nf, T.CollinearScaling ∧ -- H3
      ren.FiniteFor T 2 ∧ -- H1 finiteness through one loop
      GraphRemainderSuppressed ren T 2 ∧ -- power counting per forward graph
      (∃ k, T.treeQuarkDensity f k ≠ 0) ∧ -- nontrivial target
      ∃ (i : StructFn) (x Q μr : ℝ), 0 < x ∧ x < 1 ∧ 0 < Q ∧ 0 < μr ∧
        F ren T 0 i x Q μr ≠ 0 -- nontrivial conclusion
```
**(II) Corrected [P5.V].** The same text with the line `GraphRemainderSuppressed …` replaced by
```lean
      (∃ hLR : LeadingRegions.InclusiveDIS ren T, -- H4
        Nonempty (ApproximatorBounds ren T hLR)) ∧ -- H5
```
Old → new for [P5.V]: `(f) : ∃ ren, Valid ∧ ∃ T, …` → `∃ ren, Valid ∧ ∀ f, th.charge f ≠ 0 → ∃ T, …`. (II) implies (I) [L, scratch, by P5.S.3].

## 4. What each version shows, and circularity
For a target with H3 and H1, at `ξ = 1`:
- **Summed remainder** ([P5.S.d1], used in [P5.S.1]) is equivalent to the conclusion [L, P5.S.1 and P5.S.4]. Non-vacuity of it says that the conclusion holds for one target, no more. Not worth a separate statement.
- **Per forward graph** (I) implies the summed form [L, P5.S.h12]. No converse is known, since it excludes a cancellation between graphs. It shows that the hypotheses of [P5.S.5] are consistent. But the calculation that proves it
  also proves the conclusion for the witness, so the theorem adds nothing new *for this target*. That is no logical circle, provided the proof never uses [P5.S.4] or [P5.S.5], and proves H1 without assuming it.
- **H4 and H5** (II) are bounds on 4-d integrands in momentum space, not on the limit that appears in the conclusion. (II) is the only version that supports [P5.1] as stated. (I) says nothing about H4 and H5 together with H1.

So (I) first, and until (II) is proved the text on [P5.1] must say that joint satisfiability of H4 and H5 is open.

## 5. What [P4] gives
- **`dis_finite` at `k = 2`** [L, scratch]: for every `Q > 0`, `x`, `i`, `μr > 0`, if the renormalized PDFs `pdfRenEps T 2 a μr μr` at `ξ = x` and `Σ_Γ regionRemainderValue` have limits, then `disSum T 2` has one.
  It uses [P4.h15] at finite `ε`, [P4.h12.a], [P4.h12.b] and the kernel limit [P4.h14.e]. None of these assumes H1 or large `Q`.
- **UV values:** the lemmas behind [P5.S.h11] use H1 only through `se_finite` (`ct_oneLoop_eq_msbarDelta2`, the only use) [L]. The kernel statements hold at each `Q ≠ 0`; the final ones are stated for large `Q`. A refactor makes both explicit.
- **Region terms:** the values of `C_R Γ` are known: `T_{T}` as kernels on `f⁰`, `T_{T,x}` as the PDF integrals, nested terms 0 [L]. What is missing is the **exact graph** `Γ` and the comparison.
- **`pdf_finite`** is *not* given by [P4], which matches DIS to the PDF without computing the PDF. But the graph values are already explicit integrals (`pdfGraphValue_wil_of_transport`, `integral_endpoint_virPhi`,
  `pdfGraphValue_ladder_closed`), and the other classes vanish by legs. The UV poles and their sum `P_qq ⊗ f⁰` remain.

So one lemma per graph family serves H1 and the power counting: *for every `Q > 0` the cut sum of `remainderValueDExt` has a limit `L(Q)`, and `L = O((m/Q)^p log^N)`.*

## 6. Tasks
One run is about 60 tool calls. Sizes are judgements from the struck-line files (about 8,500 lines), not measurements.

| ID | Statement | Reuse | Runs | Needs |
|---|---|---|---:|---|
| W | witness (b): H3, support, density | scratch proofs | 1 | decision 2 |
| C | scheme `c = −C_F`, `quarkBlockKernel`; `Valid`, `se_finite` | [H2.v14], [G.34a.4] | 1 | — |
| R | UV sums from `se_finite` only and at every `Q > 0`; `dis_finite` lemma of section 5 | `GraphRemainder.lean`, scratch proof | 1–2 | — |
| V | limit lemma: continuations of each term, equality for `Re ε < 0`, dominated holomorphic sum ⟹ limit | `IsLimCont.eq` | 1–2 | — |
| B | `F ≠ 0` at `k = 0` for one large `Q` | `born_check`, `ε`-independence | 1 | W, C |
| Z | `k ≤ 1`: `dis_finite`, `pdf_finite`, remainder; zero classes at `k = 2` | `kept_of_isDIS`, tadpole and loop files | 2–3 | W |
| P | `pdf_finite` at `k = 2`, all partons, `0 < ξ ≤ 1` | section 5 | 4–6 | W, C |
| S | struck line: family lemma | study C section 5 (closed form [P, N]), routing and cut files | 4–6 | W, V |
| L | ladder: family lemma (one cut, no `uvSub`) | [P4.h11], `T_{T}` and PDF values | 5–8 | W, V |
| X | two vertex orderings with interference: family lemma, mirror | [P4.h13], UV vertex input | 12–18 | W, V |
| D | `dis_finite`, all `k ≤ 2` | R | 1 | R, Z, P, S, L, X |
| A | assembly of (I) | classification | 1 | all |

**Total (I): 34–50 runs.** The largest uncertainty is X: virtual and real cuts have different singularities at `K² → 0`, `l⁺ → 0`, and `limCont` is 0 for a single term without a continuation.

| Option | Runs | Compared with before |
|---|---:|---|
| (I) `GraphRemainderSuppressed` | 34–50 | #343: 43–64. Saved: DIS finiteness and part of the PDF task |
| (II) directly, H4 and H5 | 60–81 | study C: 66–91. Saved: its tasks F1 (PDF) 2–3, F2 (DIS) and assembly 1–2, region values in `dimReg` 3–5 |
| (II) after (I) | about 30–45 more | V2, the 4-d kernels and bounds S1, L1, X1 with less new algebra; overlap estimated, not worked out |
| summed remainder only | about 32–48 | same graphs; saves little and shows less |

**Start now, in parallel:** V (independent of every decision), C with R, and W once decision 2 is taken. Then P and S. S is the test of the method: stop and re-estimate X if S needs more than 8 runs.

### 6.L Ladder: split of the terms and numbers (run L-1)
Remainder of the only contributing cut (quark and gluon), near `ε = 0`: `E − T − U`. `E` exact cut, `T = T_{T} Γ`, `U = T_{T,x,y} Γ` (gluon in the PDF).
`C_{T,x} = C_{T,y} = 0` ([P4.h13.reg.c.u]) and the nested term `T_{T} T_{T,x,y} Γ = 0` ([P4.h13.reg.c.t], scaleless: UV pole of `U` against collinear pole of `T`). No UV value.

Common constant dropped, `P⁺ = 1`, `ρ` = density, `X_N` Nachtmann, `s = K²`, `K = k + q`, `l⁻ = y K⁻`, `l_T = y k_T + κ`, `κ² = y(1−y)s`, `S = k − l`, `z = x/k⁺`, `ŝ = 2q̂⁻(k⁺−x)`,
`M = z(1−z)|k²|`. The chain gives `S̸P̸S̸ = 2(S·P)S̸ − S²P̸`, so the two photon structures are (a) metric, (b) `P^μP^ν`:
- `E_a = ¼ ∫ρ · 2π^{1−ε}/Γ(1−ε) ∫dy (y(1−y)s)^{−ε} ⟨(Q²S⁻ − q⁻S²)/(S²)²⟩`, `E_b`: numerator `N₂/(4(P² + (P·q)²/Q²))`, with `N₂ = 2(2(P·K)(P·S) − P² S·K)S⁻ − S²(2(P·K)P⁻ − P²K⁻)` (`ladN2`, [P5.V.1.L2.d3]); for `P² = 0` this is `(4X_N²/Q²)(S⁻)²(1−y)K⁻`. `⟨·⟩`: mean over the azimuth `φ` of `κ` with weight `sin^{−2ε}φ`.
- `T_a = ¼π^{1−ε} ∫ρ (k⁺−x)/k⁺² · ŝ^{−ε} Γ(−ε)/Γ(1−2ε)`; `T_b` has no pole.
- `U_a = ¼π^{1−ε} ∫ρ (k⁺−x)/k⁺² · ((1−ε)Γ(ε)M^{−ε} + Γ(1+ε) z²k_T² M^{−1−ε})`; `U_b = 0`.

| Term | at `ε = 0` |
|---|---|
| `E` | **regular**: `k² < 0` gives `−S² ≥ |k²|Q²/(s+Q²+|k²|)`; the log of `|k²|` is integrable against `ρ` |
| `T_a` | pole `−1/ε` (collinear) |
| `U_a` | pole `+1/ε` (UV), same integrand; `T_a + U_a → ¼π ∫ρ (k⁺−x)/k⁺² (ln(ŝ/M) − 1 + z²k_T²/M)` |

Quadrature, `x = 0.3`, `m = 1`, `ε = 0`:

| `Q` | `E_a` | `E_a − T_a − U_a` | `E_b` | `E_b − T_b` |
|---:|---:|---:|---:|---:|
| 1 | 0.05255 | 6.6e-3 | 0.01798 | −8.5e-2 |
| 10 | 0.40800 | 8.6e-4 | 0.10159 | −1.5e-3 |
| 100 | 0.76838 | 1.7e-5 | 0.10310 | −1.6e-5 |
| 1000 | 1.12957 | 2.5e-7 | 0.10312 | −1.6e-7 |

Correction (2026-12-29): the first version of the last two columns dropped the `P²` terms of `N₂` although `m = 1`; `E_b − T_b` was off by up to about 20 %. The two formulas agree for `m → 0`.

So the remainder falls about like `Q^{−2}` with logs. At `Q = 10`, `E_a − T_a − U_a` is 1.71e-3, 9.2e-4, 8.6e-4, 8.5e-4 for `ε = −0.1, −0.01, −0.001, +0.001`:
finite, no pole. This is a script with my own normalization of the paper formulas; it is not the evaluator.

**Second script (run L-3): the Lean definitions.** `ladE` (from `ladF`, `lker`, `lcm'`, `ladNorm`, `ladMu`) and the region part (`ladL`, `ladB`, `regCoef`, `regCoefB`, `wF`) transcribed literally, `m = 1`, in units of `ladN e 0`:

| `x` | `Q` | `F1`: `ladE` | `F1`: `ladLim` | `F2`: `ladE` | `F2`: `ladLim` |
|---:|---:|---:|---:|---:|---:|
| 0.1 | 1 | 0.80175 | −1.0e-1 | 0.24761 | −8.1e-2 |
| 0.1 | 10 | 2.41242 | 1.6e-3 | 0.63050 | 1.3e-4 |
| 0.1 | 100 | 3.91888 | −4.3e-4 (*) | 0.93199 | −8.1e-5 (*) |
| 0.1 | 1000 | 5.42747 | −3.5e-4 (*) | 1.23370 | −7.0e-5 (*) |
| 0.3 | 1 | 0.05621 | −1.0e-1 | 0.04499 | −2.1e-1 |
| 0.3 | 10 | 0.38915 | −1.3e-3 | 0.38731 | −4.5e-3 |
| 0.3 | 100 | 0.62047 | 2.9e-5 (*) | 0.52979 | −2.6e-5 (*) |
| 0.3 | 1000 | 0.85038 | −1.8e-5 (*) | 0.66778 | −1.1e-5 (*) |
| 0.5 | 1 | 0.00674 | −3.6e-2 | 0.00632 | −1.2e-1 |
| 0.5 | 10 | 0.07828 | −1.2e-3 | 0.15361 | −5.5e-3 |
| 0.5 | 100 | 0.11592 | 6.0e-6 (*) | 0.19543 | −5.4e-5 (*) |
| 0.5 | 1000 | 0.15233 | 1.3e-5 (*) | 0.23190 | 1.2e-5 (*) |

(*) Quadrature error, not a value: a finer grid (`x = 0.1, 0.3`, `Q = 100, 1000`) changes these entries by about their own size (e.g. −3.5e-4 → −7.7e-5, 2.9e-5 → −4.6e-5). They show the cancellation of the logarithm, not the power; `x = 0.5` was not repeated.

**What is proved (Lean, Feynman gauge, `ξ = 1`).**
- Exact cut at `ε → 0`: `ladder_exact_tendsto` [P5.V.1.L2]. `S²` depends on `κ·k_T`, so `splitDR_exact` of the struck line does not apply. Route used: the component of `κ` orthogonal to `k_T` and the
  extra radius `ρ` are combined to one radius `r`; the parallel component is `w`. The cut is one dominated integral over `(k⁺, k_T, y, r, w)` on both sides of `ε = 0`; its limit is the integral at `ε = 0` (`ladE`).
- Limit of the cut sum: `ladder_sum_tendsto` [P5.V.1.L9], `0` or `ladLim`.
- Power bound: `ladLim_isBigO` [P5.V.1.L10.8], `ladLim = O((m/Q)^{1/2})` for `0 < x < 1`; and `orderBound_ladder` [P5.V.1.L10.9], `OrderBound th f .ladder`. Steps (`NonVacuityLadderBound*.lean`):
  1. `r = R sin θ`, `w = R cos θ`, `R² = 2X(k⁻ + q⁻) − k_T²`: the exact cut becomes an integral over `(k⁻, k_T, X, y, θ)`, `X = k⁺ − x_N`, the variables of the region terms [L10.1].
  2. `S² = −2T`, and the metric numerator `ladN1` is exactly `2(q⁻)²c⁺`. `∫dy dθ (1−y)/T²` is elementary [L10.2]; it depends only on Lorentz invariants (discriminant `2 x_N q⁻ |k²|`).
  3. Metric mode minus region integrand is `O((q⁻)^{−1/2})` times an integrable function, everywhere in `(X, k⁻, k_T)` [L10.5]; `x_N → x` by a Lipschitz bound.
  4. Momentum mode: kernel `= q⁻y/(k⁺)² + O(q⁻ (q⁻X(1−y))^{−1/4})` [L10.3]; coefficient `O(1/Q²)`. This step gives the exponent `1/2`.

**Open.** The exponent `1/2` is not sharp (numbers: about 2). Gauge parameter `ξ ≠ 1` is not treated. The two vertex orders are section 6.X.

### 6.X Vertex orders: poles, split and numbers (run X-1)

**Cuts.** `vertexFirst`: real cut `outerLeftG` (quark + gluon) and virtual cut `vertexG`. `vertexSecond`: `outerRightG` and `vertexRG`. All other cuts give 0 ([X2.c], [X2.d]).
Regions of each cut: `{T}` and `{T,x}`; the nested term is inside `T_{T,x}`. The UV value is 0 on the real cuts ([X3.g2]). On the virtual cuts it is `(poleFactor ε/ε)·vtxResidue`, and `vtxResidue` is
the residue of the exact Born graph minus that of its region term ([X4.b]).

**Exact cuts** at `ε ≠ 0` (script normalization: common factor `g²C_F·2π/(2π)^d` dropped, `P = (1,½,0)`, `m = 1`, `X` = Nachtmann variable, `q⁺ = −X`, `q⁻ = Q²/(2X)`, `K = k+q`, `S = k−l`,
`κ = −k² > 0`, density `ρ = (1−k⁺)² wG(k⁻,k_T)`). `N₀`, `N₂`: parts of the trace of degree 0 and 2 in the loop momentum.

- Virtual: `E_V = ∫ ρ(k⁺_V)/(2K⁻) · π^{2−ε} ∫dx₁dx₂ [−Γ(1+ε) Δ^{−1−ε} N₀ + ½Γ(ε) Δ^{−ε} N₂]`, `Δ = x₁(x₂Q² + x₀κ)`. Poles: UV from `Γ(ε)N₂`; jet pole from `x₁ → 0`, `B(−ε,1−ε)`.
- Real: `E_R = ∫ ρ/(2K⁻) ∫ds (−2π)·½π^{1−ε}/Γ(1−ε) ∫dy (y(1−y)s)^{−ε} ⟨N/(S² s)⟩`, `s = K²`. Jet pole at `s = 0`. There `S² = −(yQ² + (1−y)κ)`, which is the bracket of `Δ` with `y` as Feynman
  parameter. So the jet poles of `E_R` and `E_V` cancel at each fixed `(k⁻, k_T, y)`.

**Region terms** (proved for the evaluator, common factor `couplingFactor·ladN·regCoef`):

- `T_V`: `−½ wF (1−x)² (Q²)^{−ε} Γ(1−ε)²Γ(1+ε)/Γ(1−2ε) · (2−ε+2ε²)/(ε²(1−2ε))` (`vtxV`).
- `T_R`: `−wF Γ(1−ε)/Γ(1−2ε)/(ε(1−2ε)) · {(1−ε)[(1−x)²(Q²(1−x)/x)^{−ε}/(−ε) − W₁(ε)] − ε²W₂(ε)}` (`vtxT`). `W₁`, `W₂` are analytic at 0.
- `U_R`: `Γ(ε)[∫subF + (1−x)^{−ε}/(−ε)·(1−x)² wI(ε)]` (`vtxUR`). `U_V`: `Γ(ε) wB(ε)/ε · (1−x)² wI(ε)` (`vtxUV`).

**Poles per forward graph** (coefficients of `wF(1−x)²` for the double poles):

| pole | terms | cancels in |
|---|---|---|
| UV `1/ε`, exact Born | `E_V`; UV value | `E` |
| jet `1/ε`, `K² → 0` | `E_V`, `E_R` | `E`, before the integral over `(k, y)` |
| soft-collinear `1/ε²`, hard terms | `T_V`: −1; `T_R`: +1 | `T`, [X4.h5] |
| soft-collinear `1/ε²`, PDF terms | `U_V`: +1; `U_R`: −1 | `T`, `endQ` |
| all other `1/ε` of `T_V, T_R, U_V, U_R` | sum `wF(1−x)²/2` ([X4.h8]) | the region part of the UV value, `T` |

**Split.** `E = E_V + E_R − UV(Born exact)` and `T = T_V + T_R + U_V + U_R − UV(Born region)` are finite separately at every `Q`. The remainder is `E − T`. For `T` this is proved ([X4.a]), with limit
`vtxLim = C − c·R·ln Q²`, `C` independent of `Q`. For `E` it rests on the script.

**Numbers** (`x = 0.3`, `m = 1`; each entry is the mean of `ε = ∓0.003`). (a): contraction with `−g_{μν}`. (b): with `P_μP_ν/(1+(Q²/2x)²/Q²)`, where `T = 0`.

| `Q` | (a) `E` | (a) `T` | (a) `E − T` | (b) `E` |
|---:|---:|---:|---:|---:|
| 1 | −7.54 | −81.64 | 74.10 | −2.606 |
| 10 | −249.25 | −251.54 | 2.283 | 2.38e-2 |
| 100 | −421.45 | −421.49 | 3.9e-2 | 2.57e-4 |
| 1000 | −591.54 | −591.54 | 6.6e-4 | 2.58e-6 |

At `Q = 10`, (a) is 3.288, 2.364, 2.291, 2.275 for `ε = −0.1, −0.01, −0.001, +0.001`: finite, although single terms are up to 5.4e7 at `ε = −0.001`. The remainder falls about like `Q^{−2}` with logs
(`p = 1` is enough). At `Q = 1000` the two single `ε` values are off by ±0.3 with opposite signs, which I read as quadrature noise, so 6.6e-4 is only a rough value.
Limits of the check: it is a script with my own normalization, not the evaluator, and it is not committed. The relative factor 2 of the PDF terms was guessed; the cancellation of the double and
single poles confirms it. Independent check of [X4.d4]: the slope of the script's `T` in `ln Q²` agrees with `R` to about 0.1 %.

**Route: each cut as "poles + analytic", not V7** (`tendsto_cutSum_remainderValueDExt`). V7 needs one dominated family for both cuts in a strip. The virtual cut has a UV pole (converges for `Re ε > 0`)
and a jet pole (converges for `Re ε < 0`), so there is no such strip. The poles sit in explicit Gamma and Beta factors. The difference quotient in `k⁺` ([VSJ.10], [VSJ.14]) explains the
cancellation but is not needed.

**What is open:** `ExactVertexLimit` ([X4.d10]), i.e. `E` has a limit at every `Q > 0` and `E − vtxLim` is a power of `1/Q`. Then `orderBound_vertex_of_exact` gives `OrderBound` for both orders.

- Real cut: at fixed `k`, the mean over `(y, κ)` of a polynomial over the *first* power of the affine function `S² = k² − 2k·l`, analytic in `ε` near 0 with a dominated family, and
  continuous at `s = K² → 0`. Done: see "Real cut, run X-3" below.
- Virtual cut: the value near `ε = 0`, its two poles and the cancellation of the UV pole are proved, see "Virtual cut, run X-3" below. Its finite part at large `Q` is open.
- Mirror: region terms and UV value are the same for both orders ([X3.e], [X3.f]). Only the exact values need a mirror (complex conjugation). I found mirror lemmas only for pre-integrands.

**Virtual cut, run X-2** (`NonVacuityVertexVirt*.lean`, IDs [P5.V.1.X5.*]).

*Route:* `l⁻` contour at finite `η` first, then one Feynman parameter `τ` for the two transverse denominators that are left, then `η → 0`. Reasons:

- The evaluator does the `l⁻` integral inside the regulated one and takes `η → 0` outside all integrals. Feynman parameters for all three denominators first would need an exchange of these integrals.
- Partial fractions, used on shell, do not work: for `k_T ≠ 0` the two denominators have different centres.
- The regulated integral and `∫dτ` need not be exchanged by hand: the hard loop [P0.Ha] (`splitDR_hardLoop`) already gives the value with Feynman parameters, any centres and any polynomial numerator.

*Formulas:* `X = −q⁺`, `K⁺ = k⁺ − X`, `Q² = 2Xq⁻`. The support is `0 < l⁺ < k⁺`, in two regions (on shell only one).

| region | pole | second centre, mass | `x₁`, `x₂` |
|---|---|---|---|
| `0 < l⁺ < K⁺` | gluon | `(l⁺/K⁺) k_T`, 0 | `τ l⁺/k⁺`, `(1−τ) l⁺/K⁺` |
| `K⁺ < l⁺ < k⁺` | quark `k − l` | `k_T`, `t(1−t)Q²`, `t = (k⁺−l⁺)/X` | `1 − x₀ − x₂`, `(1−τ)t`, with `x₀ = τ(1 − l⁺/k⁺)` |

The first denominator is the same in both: centre `(l⁺/k⁺) k_T`, mass `u(1−u)κ`, `u = l⁺/k⁺`. In both regions the joined bracket is `Δ = x₁(x₀κ + x₂Q²)`, so the formula for `E_V` above has the right `Δ` ([X5.e5], [X5.e6]).

*Proved:* pre-integrand for every routing of the class ([X5.b]) and the exact form on every labelling ([X5.f1]); `l⁻` value and support ([X5.c1]–[X5.c4]); hard integrand in both regions ([X5.f2], [X5.f3]);
transverse integral for every polynomial numerator at every `0 < |ε| < 1/2`, as `Γ(1+ε−m−|S|/2)` times a `τ` integral ([X5.j1], [X5.j4]), and that the numerator is polynomial ([X5.j5]);
`η → 0` of the `τ` integral with a bound uniform in `η` for `−1 < Re w ≤ 0` ([X5.j2], [X5.j3]); the factorized parameter integral with its jet pole and an entire rest ([X5.g4], [X5.g5]).

*Open, in this order:*

1. Put [X5.f2]/[X5.f3] and [X5.j4] together. The arc term (`virtA2`) does not depend on `(v, ρ)` and has regulated integral 0 (`splitGood_const` in `SplitUVTerms.lean`).
2. The `l⁺` integral at finite `η` over the two regions (`endpointDR`), and `η → 0` under it. [X5.j3] covers exponents with `Re w ≤ 0`; the UV terms `m + |S|/2 ≥ 1` have `Re w > 0` for `Re ε < 0` and need the easy bounded case.
3. The change of variables `(l⁺, τ) → (x₁, x₂)` from the two regions to one simplex. On paper only.
4. The integral over `(k⁺, k_T)` with a dominated bound. `κ → 0` at the edge of the support has not been studied.
5. The connection to `evalD` (pattern: `struck_real_value`).

**Virtual cut, run X-3** (`NonVacuityVertexVirt*.lean`, IDs [P5.V.1.X6.*]). The value of the exact cut `vertexG` for the witness near `ε = 0` is proved.

*Route:* the map to `(x₁, x₂)` is not needed. In each region `l⁺` is scaled to `y ∈ (0,1)`; the Feynman parameter `τ` stays. All bounds are uniform in `η ∈ [0,1]` against
`(K⁺)^{−13/8} (y(1−y))^{−β} (τ(1−τ))^{−β}`, `β < 1`. The witness density vanishes linearly in `−k⁻`, which pays for `κ → 0`.

*Formulas:* `X = −q⁺`, `K⁺ = k⁺ − X`, `K⁻ = k_T²/(2K⁺)`, `T = k_T²`, `κ = −k²`, `D(k) = ` density at `k⁻ = K⁻ − q⁻`, `A`, `B` the photon weights (`photonSplit`).

- For `Re ε < 0`: value `= N(ε) [Γ(1+ε)(−(1/ε)∫famJ + ∫famR + ∫famH) + Γ(ε)∫famU]`, the four integrals analytic at 0 ([X6.7], [X6.7b]). `N = virtNrm`. The pole at `K² → 0` comes only from the region `0 < l⁺ < K⁺`, `τ → 0`.
- `famJ` alone is not the jet coefficient and `famU` alone is not the Born integrand. The scaleless tadpole of the first region is 0 at `η → 0`; a UV pole and a jet pole cancel in it. With it added to
  both coefficients ([X6.9a], [X6.9b]):
  - UV: `¼ D (A K⁻ + B (P⁻)² K⁺)/K⁺` at fixed `(k⁺, k_T)`, the Born integrand;
  - jet: `virtJet = D · T(1−y)[(A − B P⁺P⁻) q⁻ − X(A K⁻/K⁺ + B (P⁻)²)] / (2K⁺ ((1−y)κ + yQ²))`. The bracket times `T(1−y)` is the full numerator at `l = yK`, `ε = 0` ([X6.h70]).
- Virtual cut minus the UV value of the exact Born graph `= −R/ε + H(ε)`, `H` analytic at 0, `R = N(0) ∫d³k ∫₀¹dy virtJet` (`jetRes`), on every labelling ([X6.10], `virt_cut_sub_uv`).

*Target for the real cut* (`outerLeftG`, can be proved without the virtual files except the definition `jetRes`): near `ε = 0`

`evalD(real cut) = R/ε + H₁(ε)`, `H₁` continuous at 0, `R = jetRes K (virtC e) (edgeDens f)`.

Then `vtxExact` has a limit (`vtxExact_tendsto_of_real`, [X6.11]). In the real cut `y = l⁺/K⁺` is the gluon fraction and `s = K²`; `−S² = (1−y)κ + yQ²` at `s = 0`. The residue must agree at each fixed
`(k⁺, k_T, y)`: phase space `∫ds s^{−1−ε}` gives `−1/ε` and `1/S²` gives the second sign. I checked the two signs and the factor only with the formulas `E_V`, `E_R` above (script normalization), not with
the evaluator of the real cut.

*Checks:* `virtHard` at `η → 0` over the integrand of `E_V` is `−1` (sign convention of the script) to about `4e−9` in 8 cases (`ε = −0.2, −0.35`, two points `(k⁺, k_T)`, each photon mode; fixed `k` only, no
`ε > 0`). The two closed forms were found with computer algebra before the proof.

*Open:* the finite part at large `Q` (`H(0)` is only shown to exist; `ExactVertexLimit` also needs the rate), and the mirror cut `vertexRG` of the second order.

**Real cut, run X-3** (`NonVacuityVertexReal*.lean`, IDs [P5.V.1.X7.*]). Done for `outerLeftG` on every labelling.

*Final form* (`real_exact_value` [X7], witness, every `Q > 0`): for `ε ≠ 0` near 0

`evalD … (outerLeftG) ε = couplingFactor μ ε 2 · ( −J(ε)/ε + A(ε) )`, with `J` and `A` analytic at 0 ([X7.9f]).

Variables: `p = (k⁺, k_T)`, `X = k⁺ − x_N`, `y = l⁺/X`, `σ = s/(2X)`, `θ` = angle between the relative transverse momentum and `k_T`. Then `K⁻ = k_T²/(2X) + σ`, `k⁻ = K⁻ − q⁻`,
`r = √s sin θ`, `w = √s cos θ`. The Jacobian removes the factor `1/X` ([X7.5i]). At `η = 0` the integrand is

`(2X)^{−1−ε} (y(1−y))^{−ε} σ^{−1−ε} (sin θ)^{−2ε} · A(p, y, σ, θ)`, amplitude `A` = density × numerator / `S²` ([X7.d21]).

- `J(ε) = N(ε) (q⁻)^{−ε} Θ(ε) R(ε)`, `Θ(ε) = ∫₀^π (sin θ)^{−2ε} dθ`, `R(ε) = ∫ d³p dy (2X)^{−1−ε} (y(1−y))^{−ε} A(p, y, 0)`. `N(ε)` is `genNorm` with the constant `virtC` of the virtual cut.
- `A(ε)`: the same integral over `0 < σ < q⁻` with `A(σ) − A(0)` in place of `A(σ)`, times `N(ε)`.
- Residue: `J(0) = N(0) π R(0)` ([X7.10], [X7.10c]). There `k⁻ = k_T²/(2X) − q⁻` and `−S² = yQ² + (1−y)|k²|` ([X7.10a]). The outer variables are `(k⁺, k_T)`, as in the virtual cut, where the
  on-shell condition fixes the same `k⁻`; so the two residues can be compared at fixed `(k⁺, k_T, y)`. The two metric numerators are then equal, `(1−y)K⁻(x_N K⁻ − Xq⁻)` ([X7.10b]).

*Why the subtraction converges:* `|S²| ≥ 2x_N|k⁻|`, and the density is quadratic in `k⁻` at `k⁻ = 0` ([X7.7a]; linear, as used for the ladder, is not enough). So `|A(σ) − A(0)| ≤ C√σ` uniformly in `p`, `y`, `θ`
([X7.7]). For `η → 0`: `|s − iη|^{−1} ≤ s^{−1}`, integrable for `Re ε < 0` ([X7.8]).

*Other lemmas:* traces ([X7.1a]) and pre-integrand ([X7.2]) with the numerators [X5.d1], [X5.d2] of the virtual cut; two-cut form on every labelling ([X7.3]); transverse integral and hard loop for any smooth kernel in
`(c⁺, c⁻, X, K⁻, s)` ([X7.4a], [X7.5f]).

*What is left for `vertexFirst`* (status before run X-5; [X7.11], `vtxExact_tendsto_of_virtual`): if the virtual cut minus its UV pole is `couplingFactor · (J'(ε)/ε + V(ε))` with `J'`, `V` analytic and `J'(0) = J(0)`, then `vtxExact`
tends to `(dJ'/dε)(0) − (dJ/dε)(0) + A(0) + V(0)`. Open: this form of the virtual cut, `J'(0) = J(0)`, and the bound in `1/Q`. Mirror cut `outerRightG`: see "Mirror, run X-4" below.

*Numbers* (script, not committed; `x = 0.3`, `Q = 3`, `m = 1`, weights 1 and 0.1 of the photon modes):

- The numerators [X7.d13] agree with explicit 4 × 4 traces at two random points at `ε = 0`, to 14 digits (`d = 4` only; no check of the `ε` terms of the trace).
- `pole + rest` against the integral without subtraction at `η = 0`, on the same grid: 10.1700553 and 10.1700554 at `ε = −0.12`; 15.63369 and 15.63371 at `ε = −0.08`. This tests the split in `σ`, not the
  absolute value: a coarser grid moves both by about 0.2 %.
- At `η = 10^{−6}` the integral is still 15 % (`ε = −0.12`) and 27 % (`ε = −0.08`) below the limit: the approach is only like `η^{|ε|}`.
- The residue was not compared numerically with that of the virtual cut.

**Limit and bound, run X-5** (first order; `NonVacuityVertexLimit.lean`, `NonVacuityVertexBound*.lean`, IDs [P5.V.1.X9.*]).

*Limit (proved).* `genNorm·π = virtNrm` at `ε = 0` ([X9.3]) and the integrand of the real residue is `−virtJet` at each `(k⁺, k_T, y)` ([X9.1]). So `jetRes = −realJet(0)` ([X9.4]) and the jet poles cancel.
`vtxExact → E(Q) = vtxE = Φ'(0) + Ψ(0)` at every `Q > 0` on every labelling ([X9.10]). `Φ` (`vtxPhi`) is the coefficient of `1/ε` of both cuts and the UV value, `Φ(0) = 0` ([X9.8]); `Ψ` (`vtxPsi`) is the rest.

*Numbers* (script, literal copy of the Lean definitions `famJ, famR, famH, famU, realRes, realRest, vtxNum, vtxPdf, …`, not committed; `m = μ = 1`; everything over `ladN(0)·regCoef`):

| `x` | `Q` | `E` (F1) | `vtxLim` | `E − vtxLim` F1 | F2 |
|---:|---:|---:|---:|---:|---:|
| 0.3 | 1 | −0.1375 | −1.0340 | 9.0e-1 | 8.9e-1 |
| 0.3 | 10 | −3.1562 | −3.1854 | 2.92e-2 | 4.11e-2 |
| 0.3 | 30 | −4.2075 | −4.2119 | 4.3e-3 | 6.1e-3 |
| 0.3 | 100 | −5.3363 | −5.3368 | 5.0e-4 | 7.0e-4 |
| 0.3 | 1000 | −7.48817 | −7.48817 | 7.4e-6 | 1.0e-5 |
| 0.6 | 1 | −0.0400 | −0.1061 | 6.6e-2 | 8.0e-2 |
| 0.6 | 10 | −1.7428 | −1.7542 | 1.13e-2 | 3.63e-2 |
| 0.6 | 100 | −3.4020 | −3.4022 | 2.3e-4 | 7.2e-4 |
| 0.6 | 1000 | −5.05026 | −5.05027 | 8.1e-6 | 1.5e-5 |

It falls about like `Q^{−2}` with logs. `Φ(0)` is below `1e−9` in all runs. The last digits at `Q = 1000` are close to the quadrature error. (The rows `x = 0.3`, `Q = 1` use a coarser grid.)

*Bound without finite parts (proved).* Expanding `E` and `vtxC` to order `ε⁰` would need dilogarithms on both sides. It is not needed. Let `f_Q(ε)` be exact cuts minus region terms (`vtxRemF`), holomorphic on a ball that
does not depend on `Q` ([X9.15]), with `f_Q(0) = E − vtxLim` ([X9.16]). Suppose `|f_Q| ≤ C_δ Q^M` for `δ ≤ |ε| ≤ r`, any `M`, and `|f_Q| ≤ C_δ Q^{−p}` on `Re ε = −δ` for every small `δ > 0`, with `p` independent of `δ`.
The maximum principle on the half disc `Re ε > −δ`, `|ε + δ| < r`, with the barrier `exp(−ln Q · (2br w − b w²))`, `w = ε + δ`, `b r² = M + p`, gives `|f_Q(0)| ≤ C Q^{−p + 2(M+p)δ/r}` ([X9.h2]). A small fixed `δ` gives `Q^{−p/2}` ([X9.11]).
Both conditions together are `EpsSmall` ([X9.d9]). The three parts can be treated separately ([X9.17]): `vtxDR` (real), `vtxDV` (virtual), `vtxDB` (Born). `vtxDB = O(Q^{−2})` is proved ([X9.18]).
So **`EpsSmall vtxDR` and `EpsSmall vtxDV` are all that is left** ([X9.20], `orderBound_first_of_epsSmall`).

*Check that each cut alone is small* (same script, `x = 0.3`, over `ladN(ε)·regCoef`):

| `ε` | `Q` | real F1 | real F2 | virtual F1 | virtual F2 |
|---:|---:|---:|---:|---:|---:|
| −0.1 | 100 | 8.0e-3 | 5.1e-3 | −7.1e-3 | −3.7e-3 |
| −0.1 | 1000 | 9.1e-5 | 3.1e-5 | −9.0e-5 | −2.2e-5 |
| −0.05 | 100 | 1.2e-2 | 7.6e-3 | −1.2e-2 | −6.2e-3 |
| −0.05 | 1000 | 1.0e-4 | 1.5e-5 | −1.2e-4 | −2.9e-5 |

Single terms are 80 to 260. The fall is about `Q^{−2}` at both `ε`. Only real `ε < 0` was tried; no `ε` off the real axis and no check of the growth for `Re ε > 0`.

*Real cut at `Re ε = −δ`.* The danger is the region `K⁺ ~ k_T²/Q²` (`s ~ k_T²`): there `(y, θ)` integrands do not simplify, and a crude bound gives only `Q^{−2δ}`, so `p` would depend on `δ`. Remedy: `(y, θ)` are coordinates on the sphere of
directions of the gluon, the weight is rotation invariant ([X9.22]), and `S²` is linear on the sphere, so only one angle is left ([X9.24]). For the metric mode (proved, [X9.27]), with `K = K⁺`, `M = K⁻`, `t = 1 − 2y`:
`S² = ρt − c₀`, `(k−l)⁻ → M/2 + λt`, `c₀ = 2xq + Kq − xM`, `ρ² = (xM − qK)² + Q²s`, `c₀² − ρ² = −k² Q²` ([X9.h13]). These are smooth at `s → 0`; nothing depends on `s/k_T²` any more. Next steps:

1. Done ([X9.28], [X9.29]): for `Re ε < 0` pole + rest is one integral over `(p, σ, y, θ)` without subtraction, and at fixed `(p, σ)` the metric mode has one angle.
2. Done ([X9.30], `real_metric_var`): variables `z = (k⁻, k_T)` and `K`. The metric mode is `4^ε Θ(ε) ∫dz bW(z) ∫₀^∞ dK gk(x_N + K) s^{−1−ε} metY`, `s = 2K(q + k⁻) − k_T²`, `metY` = the `y` integral of `metG`. Still to do: `K → s`,
   where the shift of `K` by `k_T²/(2(q + k⁻))` is an argument shift in smooth functions, `O(Q^{−2})`.
3. `y`-integral: `−S² = 2ρ(y + (c₀−ρ)/(2ρ))`, `(c₀−ρ) ≈ wV(x, x/p)`, `2ρ ≈ 2pq`. The part with `y` in the numerator gives `vtxT`, the endpoint `y → 0` gives `vtxUR`. Error `(wV/Q²)^{1−δ}`.
4. The momenta mode has the coefficient `O(Q^{−2})` ([S5.c3]); a bound of its integral by `Q^{2−p}` is enough.

*Virtual cut at `Re ε = −δ`:* bring the two regions to the simplex `(x₁, x₂)` first (table of run X-2), since `x₁ ~ k_T²/Q²` in the first region has the same problem. Then `Δ = x₁(x₂Q² + x₀κ)`; terms with a power of `x₂` give `vtxV`, the
endpoint `x₂ → 0` gives `vtxUV`.

*Growth for `δ ≤ |ε| ≤ r`:* any power of `Q`. The constants of `famJ_bound` etc. and `polA_bound` depend on `q⁻` through compactness (`exists_numBound`, `genBox_bound`). They must be made polynomial in `q⁻`, or the reduced forms of steps 1 to 3
be continued to `Re ε > 0`.

**Virtual bound, run X-6** (`NonVacuityVertexBoundVirt*.lean`, `NonVacuityVertexBoundOneDim.lean`, IDs [P5.V.1.X10.*]). Proved: `EpsSmall (vtxDV th.nf f e i x)` for `0 < x < 1`, both structure functions ([X10.32], `epsSmall_vtxDV`).

*Statement proved* ([X10.31]): `‖vtxDV‖ ≤ C(δ) Q^{−1}` for `Q ≥ 2`, `δ ≤ |ε| ≤ 1/16`, on both sides of `Re ε = 0`. So `r = 1/16`, `M = −1`, `p = 1`. The estimate gives `(q⁻)^{−15/16} ~ Q^{−15/8}`; it was rounded down.

*Derivation* (`X = −q⁺`, `K = k⁺ − X`, `h = k⁻ + q⁻`, `T = k_T² = 2Kh`, `u = −k⁻`, `κ = T + 2(X+K)u`, `Q² = 2Xq⁻`, `S = 1 + u + T`):
1. The two regions of the cut have the same numerator polynomial and tile the simplex ([X10.4] to [X10.6]). With `x₁ = a`, `x₂ = (1−a)u'`: `Δ = a(1−a)(u'Q² + (1−u')κ)`; the `a`-integral is a Beta function ([X10.8]).
2. What is left is `J_n = ∫₀¹ u'^n (u'Q² + (1−u')κ)^{−1−ε} du'` with `−ε(Q²−κ)J₀ = Q^{−2ε} − κ^{−ε}` and `(n+1−ε)(Q²−κ)J_{n+1} + (n+1)κJ_n = Q^{−2ε}` ([X10.1], [X10.2]). The only pole near `0` is `ε = 0`, so no continuation in `ε` is needed.
3. Closed form of `virtPol` ([X10.13]) as an integral over `(k⁻, k_T)` with the weight `bW` ([X10.14]).
4. `S ≤ d q⁻/2`: `K = O(S/q⁻)`, `h = q⁻ − u`, and the metric mode is `gk(x)[(1−ε)²/(2ε²)·(T+2xu)^{−ε} − (1−ε)(2−ε+2ε²)/(4ε²)·Q^{−2ε}]` plus `O((q⁻)^{−15/16} S² (1+u^{−1/2}))` ([X10.23]). The first term integrates to `vtxUV`, the second to `vtxV` ([X10.29]).
5. `S > d q⁻/2`: crude bound times `2S/(d q⁻)`. At `h → 0` the support `T ≤ 2h` gives `1/h ≤ √2/(|k_T|√h)`, which is integrable ([X10.24]).
6. The momenta mode has the coefficient `O(Q^{−2})` and the crude bound `(q⁻)^{1/16}` ([X10.25]).

*Numbers* (script, not committed). Closed form against direct integration at one target leg, both modes, `ε = −0.08+0.05i` and `0.07+0.04i`: agreement about `1e-11`. `|vtxDV/wN|` at `x = 0.3` (only this `x`), `Q = 10, 100, 1000`:

| `ε` | `F1` | `F2` |
|---|---|---|
| `−0.08+0.05i` | 0.140, 3.4e-3, 6.3e-5 | 0.0459, 1.1e-3, 2.0e-5 |
| `−0.03+0.1i` | 0.115, 2.4e-3, 3.8e-5 | 0.0390, 7.8e-4, 1.2e-5 |
| `0.07+0.04i` | 0.141, 2.4e-3, 3.1e-5 | 0.0514, 8.4e-4, 1.1e-5 |
| `0.1` | 0.113, 1.8e-3, 2.3e-5 | 0.0421, 6.5e-4, 8.0e-6 |

Left for `orderBound_first_of_epsSmall` ([X9.20]): the same statement for `vtxDR`.

**Real bound, run X-6** (`NonVacuityVertexBoundReal{Amp,Grow,Reg,End,Bulk,Lim,Pt,Tot,Met,Mom,All}.lean`, IDs [P5.V.1.X11.*]).

*Result (proved, `epsSmall_vtxDR` [X11]):* `EpsSmall (vtxDR nf f e i x)` for `0 < x < 1` and both structure functions, with `p = 1/2`. Growth is `vtxDR_grow` [X11.9], decay is `vtxDR_decay` [X11.29]
(metric mode [X11.24], its limit [X11.23], [X11.15], [X11.16]; momenta mode [X11.28]; the rest is `cA − regCoef = O(1/Q²)` and `x/x_N − 1 = O(1/Q²)`, [X11.h40]). The proof gives `Q^{2δ−1}`; the numbers below fall like `Q^{−2}`.

*Growth (proved, `vtxDR_grow` [X11.9]).* The original integrals are used, not the reduced form. The numerators and `S²` and their Lipschitz constants on the box are at most a power of `q⁻` ([X11.1]), so the constants of
[X7.7f] and [X7.7] are too ([X11.4]); `∫ outDom = O(q⁻)`. This covers `Re ε > 0`, since `realJet` and `realReg` are already subtracted at `s = 0`. In the region terms `Q` scales out as `(Q²)^{−ε}` ([X11.7]).

*Decay on `Re ε = −δ`, metric mode.* Scale out `q = q⁻`: `h = 1/q`, `K⁻ = qm`, `m = 1 + hk⁻`, `s = 2qk`, `K = (k + hk_T²/2)/m`, `R = ρ/q`. Then `metY = −A(1−ε)4^{−ε}(q/2) · sB`, with `S² = −2ρ(y + a)`,
`a = (c₀−ρ)/(2ρ)`, `a = xh|k²|/((c+R)R)`. The only non-smooth function of `a` is the endpoint integral ([X11.10]):

`∫₀¹ (y(1−y))^{−ε}/(y+a) dy = B(−ε, 1−ε) + Γ(ε)Γ(1−ε) a^{−ε} + O(a + √a)`.

At `h → 0`, with `p = x + k`: `sB → p⁻¹[(2(1+ε)x − 2εp) B(1−ε,1−ε) − 2x(B(−ε,1−ε) + Γ(ε)Γ(1−ε) a₀^{−ε})]`, `a₀ = h·wV(x, x/p)/(2p)`. The first two terms give `vtxT`
(`(1−ε+ε²)x/p − ε²` after `B(−ε,1−ε) = −(1−2ε)B(1−ε,1−ε)/ε`), the last gives `vtxUR`. Error `√h` times a power of `1 + |k⁻| + k_T²` for `h(1+|k⁻|+k_T²)² ≤ x²/64`; outside, the density is exponentially small.

*Momenta mode.* Coefficient `O(1/Q²)`. In the sum of the four numerators the terms `K⁻l⁻(k−l)⁻(P⁺)²` and `x K⁻(k−l)⁻P⁺P⁻` cancel, and what is left is at most `C q² K⁺`. With `|S²| ≥ 2(1−y)K⁺q` the amplitude is at most `Cq/(1−y)`,
integrable against `(y(1−y))^δ`. So the mode is `O(q^{δ−1})`. (`|S²| ≥ 2x|k⁻|` alone gives only `q^δ`.)

*Numbers* (script, not committed; `x = 0.3`, `m = 1`, over `ladN(ε)·regCoef`; exact metric mode from the scaled form, momenta mode by direct quadrature; F1, `|difference|` = real cut minus region terms):

| `ε` | `Q` | region terms | `|difference|` F1 | F2 | momenta mode F1 |
|---:|---:|---:|---:|---:|---:|
| −0.05+0.08i | 10 | 16.14+22.11i | 2.9e-1 | 2.0e-1 | 4.8e-4 |
| −0.05+0.08i | 100 | 52.50+46.04i | 6.3e-3 | 3.8e-3 | 4.5e-6 |
| −0.05+0.08i | 1000 | 106.07+57.67i | 7.1e-5 | 3.0e-5 | 5.7e-8 |
| 0.06+0.05i | 10 | −22.56+20.23i | 2.9e-1 | 1.8e-1 | 1.6e-4 |
| 0.06+0.05i | 100 | −39.55+44.26i | 4.9e-3 | 2.8e-3 | 2.2e-6 |
| 0.06+0.05i | 1000 | −47.94+64.95i | 3.4e-5 | 8.0e-6 | 1.7e-8 |
| −0.1 | 1000 | 166.87 | 1.1e-4 | 5.1e-5 | 9.9e-8 |

A finer outer grid at `Q = 100`, `ε = −0.05+0.08i` changes the F1 difference from 6.33e-3 to 6.35e-3.

**Mirror, run X-4** (`NonVacuityVertexMirror*.lean`, `DimReg/SplitConj.lean`, IDs [P5.V.1.X8.*]). Done: the second vertex order follows from the first, for `ξ = 1`.

*Result* (`exactVertexLimit_mirror` [X8]): `ExactVertexLimit` for `outerLeftG`, `vertexG` implies `ExactVertexLimit` for `outerRightG`, `vertexRG`, with the conjugate limit. So only the first order has to be computed;
`orderBound_vertex_of_first` [X8.11] gives both order bounds from it.

*Why:* for every `ε` and all labellings, `evalD (right cut) ε = conj (evalD (left cut) (conj ε))`: real cut [X8.6f] (any `ξ`), virtual cut [X8.8] (`ξ = 1`). Both hold for any target with `GammaTarget` and a real tree
density, and need no statement on the size of the values.

- Conjugation of the regulated integrals ([X8.1], `SplitConj.lean`): `splitDR`, `endpointRegAny`, `limCont` of the conjugate integrand at `ε` are the conjugate values at `conj ε`, also where the integrals are junk values.
- The routing of a graph is chosen, so the two terms cannot be compared line by line. A term with one hard loop is reduced to a *profile* ([X8.2c], `LoopProfile`): breakpoints and regulated integrand as functions of the
  target leg `p` and `y = l⁺`. Its value depends on nothing else. Conjugate profiles give conjugate values ([X8.2]).
- Virtual cut: the `l⁻` integral is only a principal value. Its arc term depends on the sign of the loop variable in the routing, but not on the transverse momentum, so the regulated integral drops it ([X8.7b], [X8.7c]).
- The UV pole, the exact Born graph at `ε = 0` and `vtxLim` are real ([X8.9], [X8.10b]).

*Not checked:* no numbers were computed for the right cuts; the statement is proved in Lean only.

## 7. Not checked
- No exact graph was evaluated at `ε ≠ 0` for the vertex with the witness (b) (ladder: section 6.L). The power counting numbers of study C and `generic-targets.md` are for other profiles; I expect the same powers.
- `F = 0` with zero charges is argued, not proved in Lean. That `F ≠ 0` at `k = 2` is argued only.
- [P5.V.1] is proved for Feynman gauge only. The exponents in the proof (1/2 or 1) are not sharp; the scripts show about 2.
- The numbers of runs rest on judgement. The saving for `dimReg` in (II) assumes that the region values fit its admissibility data.

## 8. Decisions for the project lead
1. **Charge hypothesis `th.charge f ≠ 0` in [P5.V].** Recommended: yes; the statement is false without it.
2. **Witness.** Recommended: (b), factor `1 − k⁺/P⁺` per leg, as a new definition; keep `spacelikeQuarkTarget`, whose lemmas are used in the proof.
3. **Order `∃ ren, ∀ f`.** Recommended: yes; stronger, free, and it matches the theorem, which fixes the scheme first.
4. **First target.** Recommended: add (I) as a new theorem and prove it; keep (II) as [P5.V] with `sorry`. Decide on (II) after the struck line is done.
5. **Docstrings.** Recommended: in [P5.V] replace "one-loop QCD pole coefficients" by "quark block, gluon entries 0 (B138)", and say that the witness is special (section 2) and that H4 with H5 is open.
6. **Timing with #288.** Recommended: start now. Only C and P depend on the gluon switch; add the `P_gq` pole when it is merged.
7. **[R.15c.3].** Recommended: withdraw until the gluon channel is evaluated. No task above uses it.
