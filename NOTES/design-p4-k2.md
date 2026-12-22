# [P4] at k = 2 (one loop, Feynman gauge): classification and lemma plan

**Summary**
1. Script `scripts/p4_k2_classify.py` enumerates all cut graphs of order k ≤ 2 up to relabelling and flavour renaming.
2. k = 2: 778 DIS graphs (224 up to conjugations), 650 quark, 650 antiquark, 779 gluon PDF graphs.
3. 154 DIS graphs have a region, 178 region terms: 108 of type C⁰⊗f², 70 of type C¹⊗f⁰. No odd-order product occurs.
4. k = 0 and k = 1 agree with the classes proved in Lean.
5. Every C⁰⊗f² content has exactly one PDF graph. No class lacks a partner graph; the problems are in the evaluator.
6. Five blocking findings, in B94: PDF scope with target gluons, missing cut-line residue, `ctQuark` in PDF chains,
   label-dependent hard cut, K mark ignored in [GE.E26e]. The first makes [P4] false as evaluated, the second makes it vacuous.
7. PDF counterterms drop out of the region sum by [P4.d1.2] (proved), which removes one planned matching step.
8. Two K gluons match the Wilson line ordering by ordering; `ggg` graphs are not needed to complete the match.
9. Plan: definition fixes first (P4.h9), then four parallel tracks (h10–h13), then coefficient limit and assembly (h14–h16).
10. Estimate: 20 to 37 agent runs of about 60 tool calls, after the decisions in B94.

Labels: **[S]** script; **[D]** read off the definitions; **[P]** paper argument, not in Lean.

## 1. Method and validation

[S] Predicates coded literally: [G.7], [G.8], [G.16], [G.20], [G.21], [RG.5], [RG.5a]; scopes [GE.E24], [GE.E24n], [GE.E24g1], [GE.E24u],
[GE.E32], [GE.E27b], [GE.E27g], routing [GE.7], [RG.11.d12], [GE.E14n]. Nothing was truncated: up to four flavours, all target leg lists.
`ctQQG`, `ctGGG`, `ctGhostG` start at order 3 and `ctGGGG` at order 4.

| k | DIS | with region | PDF q / q̄ / g | comparison with Lean |
|---|---|---|---|---|
| 0 | 4 | 2 | 1 / 1 / 1 | the two Born handbags |
| 1 | 28 | 8 | 26 / 26 / 32 | 4 adjacent + 4 target-only ([P4.h8.s1.z2]) |
| 2 | 778 | 154 | 650 / 650 / 779 | — |

The 26 quark PDF classes at k = 1 split as 2 Wilson, 8 target-only (4 of them with all three legs on the target), 4 single-gluon target,
4 quark tadpole, 4 `ggg`, 4 ghost: exactly the disjuncts of [P4.h8.s2.z3]. Numbers count flavour patterns, not flavours.

Runs: `python3 scripts/p4_k2_classify.py 2` (list, ~4 s), `--contents` (pairing table), `--ward` (numerical factor checks).

Useful for the k = 1 agent: 2 of the 4 mixed target-only classes per operator have the `qqg` joined to its operator by a cut quark line. They are
in the PDF scope but 0 by support (section 2), and have no DIS partner.

## 2. Physical zeros

| Zero | Reason | Where |
|---|---|---|
| support | [P] a set of vertices on one side of the cut with no target leg cannot balance momentum: cut lines have `p⁺ > 0`, and `q² < 0`, or the operator gives `ξP⁺ > 0` | current with both quark lines cut; vertex with all lines cut; operator without a target leg |
| lone vertex between two cut lines and a K gluon | [S] numerically, `ū(p) k̸ v(p') = 0` | `T-Q-cL, cL-x2R cut, x1L-x2R cut, cR-x1L cut` |
| lightlike pair | [P] K gluon on the incoming leg: `k̸̂ l̸̂ = 0` (B76) | ladder, regions `{T,x}`, `{T,y}` |
| colour | `tr Tᵃ = 0`, `f^{abb} = 0` | quark, gluon and ghost tadpoles |
| Lorentz | `n·n = 0`, ξ = 1 only | gluon joining two Wilson lines (3 PDF classes) |
| on shell | scaleless, [GE.E27b] | self-energy on the cut line (its counterterm: B94 item 2) |

## 3. Region terms

[S] Contents = collinear part `A` with its attachments; orientations (side, fermion flow) counted separately. All `H` tree level here.

| Class (C⁰⊗f²) | contents | DIS terms, nonzero | DIS scope | PDF graph | PDF scope | flag |
|---|---|---|---|---|---|---|
| ladder, `A = {T,x,y}`, gluon cut | 2 | 2 | yes | same ladder | yes | B94-4 |
| leg self-energy, `A = {T,x,y}` | 4 | 4 | yes | leg self-energy | yes | — |
| vertex / real interference / ladder, `A = {T,x}`, one inner K gluon | 8 | 12 | yes | `x` + one `eikonalG` (4 per operator) | yes | B94-4 |
| two target K gluons, `A = {T}` | 6 | 12 (8 `E24`, 4 `ggg`) | yes | two `eikonalG` | **no** | B94-1 |
| one target K gluon, one target-only | 8 | 8 | yes | `eikonalG` + `qqg` | **no** | B94-1, 5 |
| target-only ladder, one side / both sides | 4 / 2 | 4 / 2 | yes | same ladder | **no** | B94-1 |
| `ctQuark` on a target leg | 4 | 4 | yes | same | **no** | B94-3 |
| two target gluons fusing at `ggg`, `ggg ∈ A` | 16 | 20 | no | same | no | B94-6 |
| gluon pair → quark, `A = {T,x,y}` | 2 | 2 | no | same | no | B94-7 |
| tadpoles on a target-only `qqg` | 32 | 0 | no | same | no | zero by colour or support |

The `C¹⊗f⁰` terms all have `A = {T}`: `H` = one-loop current vertex, real emission (4 cut gluon placements), `ctCurrent`, self-energy and
`ctQuark` on the cut line, tadpoles, and the gluon channel. [S] 70 terms: 16 in scope and nonzero, 8 on-shell insertions, 34 zero by support, 8 by
colour, 4 gluon channel. Partner of each: the same graph in the partonic sum [G.37.E35], whose `partonicTreeLegs` selects two-leg targets.

Several regions [S]: 134 graphs have one region, 18 have two, 2 (the ladder, both flows) have four: `{T}`, `{T,x}`, `{T,y}`, `{T,x,y}`.
Leg self-energies have only `{T,x,y}` (B65 (c)), and the partonic side amputates them, so no `C¹⊗f⁰` partner is missing.

DIS graphs without a region (624) need no partner in [P4]; they are remainder.

## 4. What the two sides reduce to

[P] By [P4.d1.2] (proved) `∑_R regionPdfCt` cancels in the sum over graphs, so the left side is `∑_Γ ∑_R evalD(C_R Γ)`, without `μ_f`. At finite
`ε` the right side is, from [P4.h6] and [A.1e] with the `Z¹` terms cancelling,

    i.weight x · [ C⁰ ⊗ pdfBare₂ + (F̂₂ − C⁰ ⊗ f̂₂) ⊗ f⁰ ].

| Left | Right |
|---|---|
| `evalD(T_A Γ)`, `A ⊋ {T}` | Born × the PDF graph with content `A` |
| `evalD(T_{T} Γ)`, two-leg target | partonic graph ⊗ `f⁰` |
| `−evalD(T_{T} T_A Γ)` | `−C⁰ ⊗ f̂₂ ⊗ f⁰`; both sides scaleless, 0 ([G.38.E85], [G.38.E89]) |
| `T_{T} Γ`, two target gluons, tree `H` | Born × two-`eikonalG` graph |
| counterterm graphs: `2δ₁ − 2δ₂` (+ cut line) | `2δ₁` (+ cut line) + PDF `ctQuark` pair (now 0): B94-3 |

The same finite-`ε` identity shows the pole bookkeeping that needs B94 items 2 and 3 together.

Two K gluons on the same side: [S] the numerical check gives `ū k̸₁ S(p−k₁) k̸₂ S(p−k₁−k₂) = ū · p·k₂ / p·(k₁+k₂)` to 2e-15 for
collinear massless `k₁, k₂`. With the K factors `1/(n·kᵢ)` this is the Wilson product for that ordering. Colour order therefore matches too,
and no commutator term is left over. The four `ggg` terms with `A = {T}` (cut gluon) must vanish alone: [P] contracting `VVV1` with two
collinear lightlike K momenta gives 0, since `k₁² = k₂² = k₁·k₂ = 0`. Today they are 0 by scope.

## 5. Requested special cases

| Case | Result |
|---|---|
| two gluons, both on the hard part | same side: one DIS class ↔ one PDF class; opposite sides: 1 nonzero + 1 lone-vertex zero ↔ 1 PDF class |
| one hard, one target-only | 8 contents, partner exists; needs B94-1 and B94-5 |
| Wilson orderings | term by term, above |
| `ggg` joining two target gluons | both sides 0 by scope; graph itself nonzero since B85 (B94-6) |
| target-only ladders | partner exists; needs B94-1 |
| gluon leg pair, `γ* g → q q̄` | 0 on both sides by scope (B94-7) |
| four-quark targets | no region (`target_one_quark`), PDF 0 by scope (B94-8) |
| ghost and gluon loops | in DIS graphs with a region: tadpoles only; 0 by colour. PDF ghost/`ggg`/`gggg` graphs on the target alone: Q-PDF-self |
| odd products | none: [P4] sums `k − 2j`, and C is indexed in powers of `a_s` |

## 6. Lemma plan

Runs are agent runs of about 60 tool calls. "Fix" rows need the B94 decisions.

| ID | Content | Reuses | Needs | Runs low–high |
|---|---|---|---|---|
| P4.h9.a | Fix: [GE.E32] target gluons at any order, `ctQuark` on the chain; repair k = 0, 1 users | B74, B90 work, [GE.E24i] | B94-1, 3 | 2–3 |
| P4.h9.b | Fix: routing pass over quark lines; K entry in [GE.E26e]; repair routing lemmas | [GE.7.*], B80 | B94-4, 5 | 2–3 |
| P4.h9.c | Fix: cut-line residue, hadronic and partonic; check the pole | Q-G1, [W.1b], [G.37.E22] | B94-2 | 1–2 |
| P4.h10.a | Classification at k = 2: region ⇒ one of the classes of section 3 or a zero of section 2 | [P4.h8.s1.z2], [R.15a.3.p2h] | — | 2–4 |
| P4.h10.b | Zeros: support lemma, lone vertex, lightlike pair, tadpoles | s2.z5/z6, WitnessTadpole | — | 1–2 |
| P4.h10.c | PDF classification at k = 2: paired, 0 by scope, or 0 by section 2 | [P4.h8.s2.z3] | h9.a | 2–3 |
| P4.h11.a | Relabelling invariance of `regionTermValue` for the k = 2 representatives | h64–h77, [P4.h8.s3] step 1 | h9.b | 1–2 |
| P4.h11.b | No K gluon: ladder, self-energy, target-only ladders, `ctQuark` = weight × Born × PDF graph | [P4.h7], k = 1 target-only match | h9.a, h9.b | 2–3 |
| P4.h12.a | One K gluon: vertex, real interference, mixed target-only | [P4.h8.s3] h9–h14 | h9.a, h9.b, h11.a | 1–3 |
| P4.h12.b | Two target K gluons, ordering by ordering | h12.a, `WilsonPole.lean` | h9.a | 1–2 |
| P4.h13 | `T_{T} Γ` for two-leg targets = partonic value ⊗ `f⁰`; nested terms 0; counterterm sum | [G.37.*], [G.38.E85], [R.15a.3.p2e] | h9.b, h9.c | 2–4 |
| P4.h14 | Combined hard kernel: bounds, `IsCoeffLimit` witness, limit against `f⁰` (old P4.h10) | [A.1], B37 | h9.c | 2–4 |
| P4.h15 | Finite-`ε` identity of section 4 | [P4.d1.2], [P4.h6], h10–h13 | h10–h13 | 1 |
| P4.h16 | Limit and k = 2 assembly (old P4.h11) | [P4.h5], h14, h15 | all | 0–1 |
| **Total** | | | | **20–37** |

Order: decisions → h9.a, h9.b, h9.c → {h10.a, h10.b} ∥ {h10.c} ∥ {h11, h12} ∥ {h13, h14} → h15 → h16. h10.a, h10.b do not depend on any
decision and can start now. The largest risk is h14: it needs an explicit one-loop kernel, and `f⁰` is only Hölder.

Not included: [R.15] at k = 2, `ggg` region terms, the gluon operator (B94-6, 7), finishing [P4.h8] at k = 1.
