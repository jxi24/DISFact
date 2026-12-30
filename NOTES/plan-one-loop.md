# Plan: what is left for the one-loop theorem (2026-12-26)

**Summary**
1. `dis_factorization_oneLoop` [P5.1] rests on one open theorem, [P4] at `k = 2`, and on three definitions with a `sorry` branch. Found by walking all constants it uses in Lean.
2. [R.15], [P3] and [R.15a.3] have no `sorry` of their own left. [R.15c.1], [R.15c.3], [R.15c.4] are not used by [P5.1].
3. Three problems come first: B132 (H2), B133 (evaluator), B134 (H3). Their fixes were approved on 2026-12-26 and are not implemented. As written, [P4] at `k = 2` looks false because of the first two, and unprovable because of the third.
4. The rest was checked on paper, and the main identities numerically with absolute normalization. No other false statement was found on this path.
5. Estimate: 33–47 agent runs of about 60 tool calls, up to about 10 items in parallel.
6. [P5.V] (the hypotheses can hold together) is separate and larger: 66–91 runs. It can wait.

Details: `study-p4k2-matching.md` (A), `study-p4k2-kernel.md` (B), `study-witness-dimreg.md` (C), B77 (R.15c.1).

## 1. Decisions

| # | Question | Project lead, 2026-12-26 | Blocks |
|---|---|---|---|
| D1 (#257) | B132: fix the quark block of `Z⁽¹⁾` in H2 | **done** (A), #293 | h14.g, h15 |
| D2 (#258) | B133: projected momentum at the hard end of a K gluon | **approved** (A) | h12.a0, h15 |
| D3 (#259) | B134: several gluons in `holder_gluon` | **done** (A), #293 | h12.b |
| D4 (#260) | the three `sorry` branches (B, section 7): `0` for graphs of order above two in `partonicDISValue`, `partonicPDFValue`; `0` for gluon in gluon at order two (derived: scaleless); `couplingPow` from PR #226 | **approved**, implemented 2026-12-27 on `lead/fill-sorry-branches`: the three definitions have no `sorryAx`; the only declaration with its own `sorry` under [P5.1] is `tendsto_sum_regionTermValue` [P4] | `#print axioms` of [P5.1] |
| D5 (#271) | B135: [P5.V] and [R.15c.3] | [P5.V.1] proved 2026-12-30 (`GraphRemainderSuppressed` in place of H4, H5); [P5.V] open; [R.15c.3] withdrawn | [P5.V] only |

[P4] is stated for every `k` and every `ξ`. A new theorem [P4.le2] with `k ≤ 2`, `ξ = 1` is enough for [P5.1a], which has both. Decision (project lead, 2026-12-27): [P4] `tendsto_sum_regionTermValue` is restricted to `k ≤ 2` and `ξ = 1` as part of #261 (before: it keeps its general statement); a separate [P4.le2] is not needed. Reason: with the value 0 above order two (#260) it is probably false at even `k ≥ 4`.

## 2. Tasks

**Who works on what: `scripts/lead/claims.sh`** (claims are on the issues; rules in `COORDINATION.md`). Closed issue = done.

"Now" = no decision needed. Runs from studies A and B.

| ID | Content | Runs | Needs |
|---|---|---|---|
| P4.le2 (#261) | replaced: [P4] itself now has `k ≤ 2`, `ξ = 1` | — | done |
| P4.h11.c3 (#262) | Lemma E (exchange for a radial integral), integrand identity, then the ladder | 3–4 | now |
| P4.h10.c (#263) | PDF graphs at `k = 2`: 18 in scope, 8 partners, 10 zeros | 0 | done: `PdfTwoSum.lean` |
| P4.h12.a1–a3 (#264) | comparison of continued limits; interference; vertex | 3–5 | now; a2, a3 after Lemma E |
| P4.h12.a0 (#264) | ladder `{T,x}`, `{T,y}` are `0` | 0.5 | D2 |
| P4.h12.b (#265) | two target K gluons | 3–5 | D3 |
| P4.h12 labels (#264) | labellings of the new classes | 1–2 | a2, a3 |
| P4.h13.reg.a–g (#266) | region terms = weight × kernel ⊗ `f⁰`; nested terms `0` | 9–12 | now, c after a and b |
| P4.h13.y, δ (#267) | counterterm graphs, their sum | 0 | done: #286 |
| P4.h13.anti (#268) | antiquark target from the quark one | 0 | done: `HardKernelAntiValue.lean` (partonic side) |
| P4.h14.e (#269) | `F₁` kernel from `F₂` | 0.5 | #295; open: sum over labellings and one-cut graphs for `F₁` |
| P4.h14.f (#269) | `coeff` against a Hölder density | 0 | done: #295 |
| P4.h14.g (#269) | pairing of `coeff` = kernel | 0 | done: #300 (quark), `CoeffKernelAnti.lean` (antiquark) |
| P4.g0 (#261) | tree gluon PDF is `0` | 0.3 | **done** (`MSbarScheme.pdfBare_zero_gluon`) |
| D1–D4 (#257–#260) | implement the decisions | 2–4 | decisions |
| P4.h15 (#270) | finite-`ε` identity | 0.2 | reduced to the class sums of #264 and #265: `sum_regionTermValue_two_finiteEps`, ledger `prep-270-h15.md` |
| P4.h16 (#270) | limit, axiom check of [P5.1] | 1 | h15 |

**Order**
1. First, in parallel: Lemma E, h13.reg.b, h13.reg.e. They are used most or carry the most risk.
2. D2 early: it changes `GraphExpr.lean`, and every other branch needs a full rebuild after it.
3. Then h10.c, h12.a, h13.reg.c, h14.e, h14.f, h13.y in parallel; h12.b after D3.
4. h14.g, h15, h16.

**Risks**
- h13.reg.e: bound of the vertex uniform in `η`. The limit is slow (`η^{−Re ε} ln(1/η)`), so pointwise arguments are not enough.
- h13.reg.g: nested terms are `0` on paper only. The `l_T` integral is a continuation there, so plain Fubini does not apply.
- D2: 21 files unfold the two definitions.
- Antiquarks, mirror graphs and the integrated vertex and interference values have no numerical check.

## 3. What was checked numerically

| Statement | Result | Script |
|---|---|---|
| ladder `{T,x,y}` = weight × Born × PDF ladder, pointwise | 3e-15, 40 points, `D = 4, 6` | `study_a_chain.py` |
| vertex, interference, two K gluons, pointwise | 2e-14 | same |
| exchange of `∫dk⁻` with the continued `l_T` integral | 1.4e-7 or better, cusp amplitude | `study_a_exchange.py` |
| real region terms = kernel ⊗ `f⁰`, absolute | 2e-7, `ε = −0.3, −0.45` | `study_b_region_kernel.py` |
| vertex region term, `η → 0` | 2e-3 and 5e-5 at `η = 1e-12` | same |
| `δ` terms cancel; `F₁` from `F₂` | 1e-13; 12 digits | `study_b_checks.py` |
| H5 for the witness at `k = 2`: remainder `∼ m/Q` | falls by about 9–10 for `Q × 10`, up to `Q² = 1e9`; ladder without the `{T,x}`, `{T,y}` terms, i.e. with D2 | `study_c_k2_remainder.py` |
| struck line: dim-reg value → 4-d integral | 1e-6 | `study_c_struck_dimreg.py` |

The lead reran every script on 2026-12-26: same numbers.
Not multiplied out in the scripts: colour, labelling factors, common measure factors (compared by reading). The scripts copy the Lean definitions by hand; the Lean evaluator was not run.

## 4. After [P5.1]
- [P5.V]: witness route of study C, section 6. Start with V0, V2, V4.
- [R.15c]: only if dropping `dimReg` from H5 is a goal. [R.15c.1] and [R.15c.4] need the power-growth condition of B77; [R.15c.3] is not usable now (B135).
- Beyond one loop (project lead, 2026-12-28): roadmap #307, shared infrastructure for Drell–Yan #308. Now only audits and paper studies: A02, B01, SF01, G01 (B170), SF08 (#316), target identities (#321). A01 on hold; issues with the label `parked` wait.
