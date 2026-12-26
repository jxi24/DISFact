# [P4.h10.a], [P4.h10.b]: region terms at k = 2, current list and Lean form

Replaces the DIS side of the tables in `design-p4-k2.md` §2, §3 (written before Q-TLEG and B107).
Labels: **[S]** script, **[P]** paper argument, **[L]** Lean. Rules: `IsDIS` with `no_target_leg` [G.20c], regions with [RG.5b].

**Correction (2026-12-26):** the ladder terms with `A = x` or `y` have no partner; they must be `0`, which needs B133. The interference term is the partner of that PDF graph. Plan: `plan-one-loop.md`.

**Summary**
1. [S] 154 kept graphs, 42 with a region, 58 region terms. Up to conjugations: 13 graph classes, 19 region terms.
2. [S] 34 of the 42 graphs have two `qqg` vertices, 4 have `ctCurrent`, 4 have `ctQuark`. No `ggg`, `gggg`, ghost, `ctGluon`, `ctGhost`.
3. [S] Every `C⁰⊗f²` term has exactly one PDF graph of equal content. No partner is missing.
4. Zero: tadpoles (colour), virtual struck-line self-energy (scaleless). Nothing else in the list is zero.
5. The support zeros, the lightlike pair, and `f^{abb} = 0` need no lemma any more (section 3).
6. The gluon-target classes are outside the evaluator's scope on both sides (B94 item 7).

Commands: `python3 scripts/p4_k2_classify.py --rg5b` (counts), `python3 scripts/p4_k2_class_list.py` (the list, edge by edge).

## 1. The classes [S]

`c`, `c'` = left, right current; `x`, `y` = `qqg` vertices; words follow the quark line. "n" = number of graphs (sides, flow, and for the tadpole
equal or different flavours). `A` omits the target `T`.

| Shape (Lean) | quark line | gluons | n | regions `A` | terms |
|---|---|---|---|---|---|
| `ladder` | `T x c c' y T` | `x y`, cut | 2 | `∅`, `x`, `y`, `xy` | 8 |
| `outer m m` (vertex) | `T x c y c' T` | `x y`, `y` on the side of `x` | 4 | `∅`, `x` | 8 |
| `outer m (!m)` (real interference) | same | `x y`, cut | 4 | `∅`, `x` | 8 |
| `struck none` (real) | `T c x y c' T` | `x y`, cut | 2 | `∅` | 2 |
| `struck (some b)` (virtual) | same | `x y` on side `b` | 4 | `∅` | 4 |
| `wilson (some b)` (two K gluons, same side) | same | both end at `T` | 4 | `∅` | 4 |
| `wilson none` (one K gluon per side) | same | both end at `T` | 2 | `∅` | 2 |
| `tadpole m` | `T x c' T`, loop `c y` | `x y` | 4 + 4 | `∅` | 8 |
| `gluonLadder` | loop `x c c' y` | both end at `T` | 2 | `∅`, `xy` | 4 |
| `gluonBox` | loop `x c y c'` | both end at `T` | 2 | `∅` | 2 |
| `ctCurrentLeft/Right`, `anti…` | triangle | — | 4 | `∅` | 4 |
| `ctStruck` | `T c ctQuark c' T` | — | 4 | `∅` | 4 |
| **sum** | | | **42** | | **58** |

## 2. Value and partner

| Term | order | scope | value | partner |
|---|---|---|---|---|
| `ladder`, `A = xy` | C⁰⊗f² | E24 | nonzero | PDF ladder [S] |
| `ladder`, `A = x` or `y` | C⁰⊗f² | E24 | nonzero | PDF: `x` + one `eikonalG`, cut gluon [S] |
| `outer`, `A = x` | C⁰⊗f² | E24 | nonzero | PDF: `x` + one `eikonalG` [S] |
| `wilson`, `A = ∅` | C⁰⊗f² | E24 | nonzero | PDF: two `eikonalG` [S] |
| `gluonLadder`, `A = xy` | C⁰⊗f² | none | 0 by scope | PDF: gluon pair to quark, also out of scope (B94-7) |
| `ladder`, `outer`, `struck none`, `A = ∅` | C¹⊗f⁰ | E24 | nonzero | same graph in the partonic sum [G.37.E35] |
| `ctCurrent`, `ctStruck` | C¹⊗f⁰ | E24 | nonzero (`ctStruck`: `−½δ₂` × Born, B94-2) | same partonic graph |
| `struck (some b)` | C¹⊗f⁰ | E24 | **0**, scaleless [GE.E27b] ([P4.h10.b.1]) | same, 0 |
| `tadpole` | C¹⊗f⁰ | none | **0**, `tr Tᵃ = 0`; in the evaluator by scope ([P4.h10.b.4]) | same, 0 |
| `gluonLadder`, `gluonBox`, `A = ∅` | C¹⊗f⁰ | none | 0 by scope | partonic gluon channel, also out of scope (B94-7) |

Counts [S]: C⁰⊗f² 22 terms (ladder 6, outer 8, wilson 6, gluon pair 2), C¹⊗f⁰ 36, together 58. The 24 C⁰⊗f² terms of
`design-target-legs.md` included the 2 removed by [RG.5b] (B107).

## 3. Zeros of `design-p4-k2.md` §2 that are no longer needed

| Zero | Now |
|---|---|
| support (30 terms) | not regions, [RG.5b] |
| lone vertex between two cut lines and a K gluon | not a region, [RG.5b] (`x` with both quark lines cut) |
| lightlike pair (B76) | was on a target leg, excluded by [G.20c] |
| `f^{abb} = 0`: `ggg`, ghost tadpoles | [RG.5a]: a tadpole on a hard line separates off a part without photon ([P4.h10.a.c3], [P4.h10.a.c4]) |
| self-energy on the cut line | needed: [P4.h10.b.1] |
| `tr Tᵃ = 0` | needed: `tadpole`. [RG.5a] does not exclude it, because the loop contains a photon vertex |

## 4. Lean form

No enumeration of labelled graphs. A graph with vertices `T, c, c', x, y` is fixed up to relabelling by its *skeleton* `(n, J, s)`: the next vertex
along the quark flow, whether the two gluon ends are joined, and the sides ([P4.h10.a.m4], from the general matching lemma [P4.h10.a.m1]).

| Step | ID | Content |
|---|---|---|
| vertices | [P4.h10.a.c5] | target, two currents, two `qqg`; or one `ctCurrent` / `ctQuark` of order 1 |
| skeleton | [P4.h10.a.c6] | exists; quark flow injective, flavour conserved |
| restrictions | [P4.h10.a.c9] | from [G.20c], [RG.5a], [RG.5b], `photon_reach`, `target_cut`, `target_one_quark`, `H_connected`, `attach_not_cut` |
| finite check | [P4.h10.a.m18] | 209 injective flows × 8 choices of `J`, `s` leave the shapes (`decide +kernel` on `Fin 5` data) |
| `ctQuark` | [P4.h10.a.2] | `ctStruck` |
| regions | [P4.h10.a.3] | `A(R)` is in the list `contents` of section 1 |
| result | [P4.h10.a] | `orderTwo_classification`: labelling class, numbering `V` of the vertices, content of `R` |

| zeros | [P4.h10.b.1], [P4.h10.b.4], [P4.h10.b.5] | virtual self-energy; tadpoles; gluon targets (scope only). The last two from [P4.h10.b.2]: a vertex no quark line from the target reaches |
| for consumers | [P4.h10] | `sum_regionTerm_two_eq_zero_or`: region sum 0, or `Γ` in a live class |
| converse | [P4.h10.a.s2], [P4.h10.s9] | the shapes and `ctStruck` are in `disGraphs nf 2` |
| sum over classes | [P4.h10.s] | `sum_regionTerm_two_eq_classes`: live shapes + `ctCurrent` triangles + `ctStruck`; classes disjoint [P4.h10.s14] |
| PDF counterterms | [P4.h10.s17] | `∑ regionTermValue` = `∑ evalD (regionTermExpr …)` over `disGraphs nf 2`, by [P4.d1.2] |
| regions = contents | [P4.h10.r] | `sum_region_eq_contents`: `∑ R` = sum over `contents`; every listed content is a region [P4.h10.r1] |

The consumer (as `sum_regionTermValue_one_eq_adjacent` at k = 1) gets the class of `Γ` and can drop the zero classes. All zeros are
for the evaluated region terms, without the PDF counterterm of `regionTermValue`, which cancels in the sum over graphs [P4.d1.2].
Graphs without a region have an empty region sum.

## 5. Ladder, `A = {T, x, y}` ([P4.h11])

**Result: it matches on paper, factor by factor. Both values are closed-form integrals in Lean; their identity ([P4.h11.c3]) is open.** Labels: [D] read off the definitions, [P] paper, [S] script.
The PDF ladder [P4.h11.d2] has the vertices and the pairing of the DIS ladder; the cut line `c c'` becomes the cut Wilson line [L].

| Factor | DIS, `T_{T,x,y}` | PDF ladder | |
|---|---|---|---|
| number of labellings, label factor | `5! 12!`, `1/(5! 12!)` | same | [L], [D] |
| loops, measure | 2, `(2π)^{-8} (2π)^{2ε}` | same | [D] |
| coupling | `couplingFactor μ ε 2` | same | [D] |
| cut gluon | `π θ(l⁺)/l⁺` | same | [D] |
| cut quark / Wilson line | hard cut `π θ(q̂⁻)/q̂⁻`, `p⁺ − l⁺ = xP⁺` | pin `ξP⁺` at `ξ = x`, factor 1 | [D] |
| chain | hard trace × `γ^α k̸ (γ⁺/2) k̸ γ_α`, `k = p − l`, reduced in `d` dimensions | `γ^α k̸ (γ⁺/2) k̸ γ_α` | [P]; ratio constant to 1e-15 at 40 points [S] (`b104_region_terms.py`) |
| photon part | `1/(4π)`, projectors, `e_f²`, `π/q̂⁻`: the Born coefficient, as in [P4.h7] | — | [P] |
| subtraction | none, `{T,x,y}` is minimal [P4.h11.b4] | — | [L] |
| variables | outside `p⁻, p_T`, inside `l⁺, l_T` | outside `p⁺, p_T`, inside `p⁻, l_T` | Fubini at `Re ε < 0`: open |

- The script fixes the ratio to be constant (−4π² in its units, the same for the rung and for the real Wilson graph). It does not test the absolute normalization.
- **Absolute normalization** [D], read off the definitions (not proved in Lean, no numerical check): it matches.
  - Common to both sides: `(2π)^{-8} (2π)^{2ε}`, `π θ(l⁺)/l⁺`, `1/(5! 12!)`, the coupling of order two, `ctCoeff = 1`, no closed fermion loop, gluon entry `−1`.
  - DIS only: `(π/q̂⁻) · 1/(4π) · tr(M_hard γ⁻/2)` ([GE.E29k], [GE.E26e], [GE.E24z4]). By [P4.h7.h13] `bornHardMatrix_cut_weight` this is `i.weight x · e_f² · (1/2 or 1)`.
  - The outer piece of [GE.E24z2] is `[L(h_k) ⋯ L(h_b)] γ⁺/2 [L(h_a) ⋯ L(h₀)]`, the PDF chain [GE.E32e] with sign `s = 1`.
  - Change of variables: `P⁺ = l⁺ + xP⁺`, `v = p_T − l_T`, `k⁻ = p⁻ − l⁻`, Jacobian 1 at fixed `ρ`.
- **Labelling** [P]: the tree [GE.7b6] takes the quark line `x c c' y` first, so the chords are always one target leg and the gluon. The outer variable is
  the target leg for every labelling. (With the cut quark as a chord the outer integral would diverge for `Re ε < 0`.)
- **B126** [P]: `q` runs through `c c'` only (path of length one). The gluon does not carry `q`, and the hard cut already uses `factorTerm`. Values do not
  depend on (A) or (B).
- `limCont` uses the integrals only at `Re ε < 0`. Equal integrals at each `η` therefore give equal values, also if no continuation exists.
- **Timelike target legs**: for `p² > 0` both values are 0 (`1/(k⁴ + η²)` grows like `1/η`); consequences in `NOTES/questions/Q-TIMELIKE.md` (decided (A)).

## 6. Status and estimate

| ID | Content | Status |
|---|---|---|
| P4.h10.s, .r | sum over classes, regions = contents | proved |
| P4.h11.d2, .a1–.a6 | PDF ladder, in `pdfGraphs`, number of labellings | proved |
| P4.h11.b1–.b4 | `{T,x,y}` is the region with 3 vertices, `C_R = T_R` | proved |
| P4.h11.b5 | `limCont (C w) = C limCont w`; only `Re ε < 0` is needed | proved |
| P4.h11.c0a, .c0b | both values as a continued limit of [GE.E29n] integrals | proved |
| P4.h11.c1a–.c1f | every labelling: loop coordinates are the gluon or a target leg, never the cut quark line | proved |
| P4.h11.v | closed form of [GE.E29l] with two cut lines and two loops (`TwoCut`), any graph | proved |
| P4.h11.c1 | relabelling invariance of `T_{T,x,y}`, at every `ε`; `evalD_ladder_relabel` gives the value as an integral over `p`, `l` | proved |
| P4.h11.c2 | relabelling invariance of the PDF ladder, at every `ε`; `pdfGraphValue_ladder_closed` gives the value as an integral over `p`, `k` (`pdfValue`, `pdfInt`) | proved |
| P4.h11.c3.d | c3 follows from `topValue = C · pdfValue` for `Re ε < 0`, small `η` (`evalD_ladder_top_of_integral`) | proved |
| P4.h11.c3 | representatives: `T_{T,x,y}` = weight × Born × PDF ladder | TODO |
| P4.h11.c | class sum of the ladder | proved from c1–c3, so it rests on the `sorry` of c3 |
| P4.h10.c | classification of the PDF graphs at k = 2 | not started |

The statements of c3 (`sorry`) and of the class sum c are in `DISFact/Assembly/OrderTwoLadderSum.lean` at commit 242f5cb, not on `main` (CI rejects a new
`sorry`). To resume: `git checkout 242f5cb -- DISFact/Assembly/OrderTwoLadderSum.lean`.

Steps left for c3, i.e. for the hypothesis `hI` of `evalD_ladder_top_of_integral`:

1. Integrand: `topInt = C ·` (integrand of `pdfInt`) at the change of variables above. Needs the pieces [GE.E24z2] of `ladderChain` at the cuts `(1, 3)`,
   `labelsPaired`, and the index sums: the two `Assign` types differ at the half-edges `2, 3, 4, 5`, so both colour sums are reduced first (model [P4.h7.h18]).
2. Order of integration: `∫ dp⁻ d²p_T dl⁺ [∫ d²l_T dρ]` against `∫ dP⁺ d²P_T [∫ d²v dρ ∫ dk⁻]`. The bracket is `splitDR`, which at `Re ε < 0` is a
   continuation: the `l_T` integral diverges logarithmically at `ε = 0` for fixed `p`, more strongly for `Re ε < 0`. So this is not plain Fubini: the
   continuation has to commute with `∫ dk⁻`, and `splitDR` with the shift `v = p_T − l_T`. `radialDimReg_translation` gives the shift only off a
   discrete set of `s` and only for `admissible` integrands; the integrand here contains `T.amp`. Not checked whether `T.CollinearScaling` is enough.

Relabelling invariance is stated for the ladder only. For the struck line it is false before B126 (B) is on `main`; state it for the other classes after that.

Region terms that need a Wilson-line gluon (P4.h12): `ladder` with `A = {T,x}`, `{T,y}`; `outer m m` and `outer m (!m)` with `A = {T,x}`; `wilson (some b)` and
`wilson none` with `A = {T}`. In `{T,x}`, `{T,y}` of the ladder the nested term `T_{T,x} T_{T,x,y} Γ` is subtracted; its value was not checked here.

Estimate, in agent runs of about 60 tool calls (a guess from the k = 1 work, where the same steps took about 6000 lines):

| Step | Runs |
|---|---|
| h11.c3 (integrand identity, then Fubini with the continued `l_T` integral) | 2–4 |
| h12.a one K gluon, h12.b two K gluons, with h10.c | 4–7 |
| h15 | 1 |
| h16 | 0–1 |

### c3: status

[P4.h11.c3] `evalD_ladder_top_eq_pdfLadder` and the class sum [P4.h11.c] `sum_ladder_top_eq_pdfLadder` are in `DISFact/Assembly/OrderTwoLadderSum.lean`.
The proof does not use plain Fubini on the `l_T` integral. Order of the files (all `DISFact/Assembly/OrderTwoLadder*.lean`):

- `Exchange`, `Fubini`: the kernel `ladKer`, its continued transverse integral `ladPhi`, and `integral_ladKer_exchange` (absolute convergence only for `ladPhi`).
- `Amp`: `T.CollinearScaling` gives continuity, support and decay of the weights (`ladderAmp_of_H3`).
- `Flat`, `Point`: Dirac matrix of the rung (`flatMatD_rungLine`, needs `d ≠ 4`) and the two pieces of the DIS chain.
- `Index`: the two index sums agree (`sum_ladder_assign`).
- `Pre`, `Dis`, `DisPoint`: pre-integrands of the PDF ladder and of the DIS region term at a point.
- `Match`, `Integral`: both integrands as `ladK`, and `topValue_eq_pdfValue` at `Re ε < 0`, `‖ε‖ < 1`.
