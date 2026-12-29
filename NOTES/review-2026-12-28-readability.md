# Review C: simplification and readability (2026-12-28, worktree DISFact-p3k2 at 2f93f78)

Method: Lean environment traversal (`import DISFact`, all DISFact constants, their types and bodies; scripts and tables, not committed, in
`revC/`: `trav.lean`, `an*.py`, `dup.py`). "Reached" = used, directly or not, by `dis_factorization_oneLoop`.
"Decl lines" = lines inside declarations with docstrings. Collins checked in the local copy.
Paths: `A/` = `DISFact/Assembly/`, `G/` = `DISFact/Graphs/`. No CRITICAL finding in this topic.

## 1. Dependency path [verified in Lean]

| | files | file lines | source decls | decl lines |
|---|---|---|---|---|
| whole project | 769 + root | 256,398 | 13,547 | 223,949 |
| import closure of `Main.lean` | 435 | 164,177 | | |
| **reached by P5.1 today** | 376 | 146,344 | 5,838 | 93,277 (42 %) |
| + theorems named in the P4.h15 ledger (`NOTES/prep-270-h15.md`), needed soon | 551 | 203,932 | 8,783 | 139,921 (62 %) |
| + P5.V witness and R.15c | 584 | 215,212 | 9,530 | 157,078 |
| + Wilson axioms P0b | 600 | 220,244 | 9,801 | 161,741 (72 %) |
| in none of these | 169 files with nothing used | 35,420 | | 64,513 decl lines, including unused decls in used files |

- 58 % is off the path today, but only about 28 % is off every known target. The ledger roots were matched by name, so row 4 is approximate; #264/#265 work may use more.
- **The only `sorry` on the path is [P4], `A/Factorize.lean:643`, branch `k = 2`.**
- 51 files (8,710 lines) are imported by nothing except the root file. 987 theorems (16,634 decl lines) are referenced by no declaration.
- 59 files (17,833 lines) are imported by Main's closure although nothing in them is used. Largest: `A/WitnessDimReg` 2,140, `A/UVCatEarsSplitR2Meas` 896, `A/WitnessQuarkCuts` 632.
- Largest files unused by every target: `G/PartonicPDFScaleless` (2,553), `DimReg/SplitBubbleLine` 896, `A/UVCatEarsSplitR2Meas` 896, `DimReg/BubbleIBPGeneral` 868, `A/BornCatEarsLimit` 700 (H.B1 check), `DimReg/LebesgueProof*` (3,105 together, P0a.4), `A/UVCancelVertexLeftKHAvg` 594, `G/GluonPDF*` (6,654, work in progress for #288, not dead).
- Off-path is not the same as useless: P0a.4, H.B1, P0.M2 are checks a reader wants. Dead proof attempts and checks should be told apart.

**Where the reached lines go** (exclusive cost = decl lines that disappear if the theorem is assumed):

| Input of P5.1a | exclusive decl lines | share |
|---|---|---|
| UV mismatch, both parts | **63,180** | **68 %** |
| - of these exclusive to `tendsto_sum_remainderUVValueD` [R.15a.3] | 33,506 | 36 % |
| - exclusive to `tendsto_sum_notKeep_remainderUVValueD` [R.15a.3.E], four-quark cat's ears | 20,287 (67 files) | 22 % |
| [P4], with `k = 2` still open | 13,026 | 14 % |
| - of these the `k = 1` Ward step | 9,678 | 10 % |
| [P3] remainder bound | 31 | 0 % |

**What must be trusted.** The statement of P5.1 (types, and bodies of definitions, no proofs) reaches 788 declarations, 5,954 lines; 3,302 of them are in `G/GraphExpr.lean`. A physicist who trusts Lean needs to check these 6k lines, not 256k. This number is in no document.

## 2. Findings

### C1 MAJOR: two thirds of the proof is a step Collins does not have, and no reader document says so [verified]
- The remainder is a 4-d integrand with ray UV subtractions (`G/GraphValues.lean:27-72`), while the DIS sum uses MS-bar counterterm graphs. [R.15a.3], [R.15a.3.E] show that the two agree up to a power-suppressed `L Q` (`A/Factorize.lean:99`, `:199`; `L` is not 0 because of the ε-slope of the photon projector times a pole).
- Neither `Main.lean`, the blueprint nor the README mentions `L Q`, `Keep` or the non-`Keep` term. The proof map (`Main.lean:23`) still says `F = Σ∫remainder + lim Σ region terms`; the Lean statement [R.15] (`A/Factorize.lean:276`) has two more terms.
- 20k lines treat four-quark graphs, which are higher twist, only to bound this mismatch.
- Fix now (docs, ~20 lines): a paragraph in `Main.lean` and the blueprint. Fix later: a remainder that is a renormalized dim-reg object (#48) needs no comparison; the size above is an argument for doing #48 before two loops. It changes H5 and [G.35], so it is the lead's decision. Confidence that #48 removes most of it: argued, not proved.

### C2 MAJOR: the blueprint omits clauses of H5, H2 and H1 that the theorem assumes [verified]
- H5 `dimReg` (`DISFact/Regions/Hypotheses.lean`, last field of `ApproximatorBounds`; `DimRegContinuityAt`): dominated-convergence data for the d-dimensional remainder. It is absent from the H5 row, `docs/blueprint.md:72`. It is not one of "the standard analytic inputs" of Collins 10.7, and it is approved (B21), so only the text is missing.
- The same docstring says that H5 excludes targets whose `γ⁻` component does not vanish at `k⁻ = 0` (B103, B105). Not in the blueprint.
- H2 `ct_ward` (`δ₁ = δ₂`, B53) is absent from `blueprint.md:69`; H1 `se_finite` (B16) from `:68`.
- Fix: four sentences in the blueprint; no Lean change. The lead approves, since the blueprint is the source of truth.

### C3 MAJOR: a reader cannot see that the gluon channel is 0 by evaluator scope [verified; the fact is known: plan-gluon-channel.md, #288]
- `Σ_a` in P5.1 runs over the gluon, but the gluon-operator PDF evaluates to 0 (`A/GluonTreePdf.lean:154`, `:169`; `G/GraphExpr.lean:6082-6094`), and gluon-target DIS graphs have region sum 0. `coeff ren 1 i .gluon` may be the default 0.
- `NOTES/plan-gluon-channel.md` says "The present theorem covers the quark channel only". `Main.lean`, README (`:54`) and the blueprint do not; README says that `a` runs over the gluon.
- Fix: one paragraph in the [P5.1] docstring and README until #288 lands.

### C4 MAJOR: P5.1 does not say what `C` is [verified]
- The conclusion is `∃ C`, regular. `coeff_regular` (`A/Coefficient.lean:169`) holds by construction: `chooseCoeff` returns a regular limit if there is one, else 0. So `Regular` carries no physics, and a physicist cannot read off the textbook coefficient.
- The content exists: `isCoeffLimit_coeff_one`, `conv_coeff_one_treePdf` (`A/HardKernelCoeffOne.lean:392`, `:412`) identify the action of `coeff ren 1 i (.quark f)` on tree PDFs with `e_f² hardLimit i`.
- Fix: after P4.h15/h16, a corollary with explicit `C⁽⁰⁾`, `C⁽¹⁾` for quarks and antiquarks (`isCoeffLimit_coeff_one_antiquark` in `A/CoeffKernelAnti.lean` has the antiquark side). About 50-100 lines, new statement, no frozen one touched. This is the theorem to show to physicists. I did not compare `hardLimit` with Collins 9.9 or the literature.

### C5 MAJOR: the [G.35] docstring describes a contour deformation that the code does not do [verified]
- `G/GraphValues.lean:52-58` states the B15 (b′) deformation as part of the definition. The evaluator says "Not yet included" (`G/GraphExpr.lean:5506`); no definition on the path uses `Foundations/Contour.lean`, which nothing uses.
- Consequence: a reader believes that ring zeros of timelike target legs are treated. H5 has to exclude such targets instead.
- Fix: 5 lines of docstring. Whether the spacelike clause of H3 (total momentum only) makes the detour unnecessary at one loop is a question for the lead; one leg may still be timelike.

### C6 MINOR: 3,576 decl lines prove a cancellation that is no longer used [verified]
- `ctHandbag_partner_sum_eq_zero` and `…_anti` (`A/FactorizeRemainder.lean:792`, `:891`) have no user. They exclusively need 3,576 off-path decl lines in 19 files, mostly `PartnerIdentity*`. Of the 24 `PartnerIdentity*` files (11,927 lines), 6,420 decl lines are reached, for values used elsewhere.
- Probably a leftover of the Q-TLEG and B95 changes (inferred). Fix: confirm with the lead that [R.15a.3.p2j] is obsolete, then remove or move to `Archive/`. One agent run.

### C7 MINOR: wrong Collins section [verified]
- `C_R Γ = T_R(Γ − Σ C_{R'} Γ)` is cited as §10.8 in `DISFact/Subtraction/Identity.lean:8` and `Main.lean:26`. It is (10.3), (10.4) in §10.1.4 (p. 317). §10.8 is "Sudakov form factor factorization: first version" (p. 359).

### C8 MINOR: P3.A is not on the path [verified]
- `Main.lean:24-25` says [P3] goes through the abstract [P3.A]. The proof uses [I.4] (`Subtraction/Remainder.lean:74`); `remainder_isBigO_of_weights` is unused by it. This is #87.

## 3. Duplicated structures

Text repeated verbatim is small: 14,312 of 201,405 code lines lie in repeated 8-line blocks, mostly inside one file (`UVCatEarsOrdinaryLabel`, `UVClassifyLabel`, label enumerations). The duplication is of argument, not of text.

| Pair | Size (file lines) | Can reversal or mirror replace it? | Possible saving | Risk |
|---|---|---|---|---|
| `PartnerIdentityAnti*` (8 files) against quark files; `Lift` 67 %, `ProjectedHi` 59 %, `ProjectedLimit` 51 %, `Projected` 48 % identical lines | 4,254 | yes in principle, by `CutGraph.rev` + `cjTarget`; first drop what C6 frees | 2,000-3,000 | medium: needs `preIntegrandD_rev` for counterterm vertices |
| `AssemblyBornCutAnti` against `AssemblyBornCut` (68 % identical) | 478 | yes, one tree graph | 300-400 | low to medium: 10 lemmas are used outside |
| `HardKernelAnti*` (15), `OrderTwoAnti*` (9) | 7,145 | no: these **are** the reversal | 0 | |
| `UVCancelAnti*`, `UVVertexAntiLeft`, `UVCrossedRev`, `UVVertexRight*` (14) | 4,712 | already a mirror (`γ⁰T†γ⁰`) and a conjugation (`C T C`) | small | |
| F1/F2 | | already generic in `StructFn` (`hardKernel`, `hardLimit`) | 0 | |

- `disOneLoop_rev` (`A/HardKernelAntiValue.lean:104`) is general: any `Γ` with `gPower = 2`, Feynman gauge. `termEvalDBare_revTerm` (`A/OrderTwoAntiMirror.lean:324`) is not: it assumes equality of the two pre-integrands, which is proved graph by graph (`OrderTwoAntiLadder*`, `OrderTwoAntiReal*`), and it excludes PDF counterterms, on-shell insertions and tree terms.
- So the useful missing lemma is one `preIntegrandD_rev` for a general DIS graph with one open chain. Estimate 500-900 lines (my guess, from the per-graph versions). It would replace the per-graph equalities, serve #264 antiquark flow, and be needed at two loops.
- Do not refactor finished one-loop files for its own sake. Prove the general lemma when the next antiquark class needs it.
- `collinearPart`/`maximalPart` against `collinearSubtracted`/`maximalTerms`: known (review-2026-12-06, item 4), still there.

## 4. The proof in physics words

| Step | Lean | Collins | Recognisable? |
|---|---|---|---|
| Target as a blob, legs with full propagators | `TargetSubgraph`, `CollinearScaling` (`G/FeynmanRules.lean`) | (8.67), Fig. 8.12 | yes; H3 has more clauses than the book |
| Structure function = sum of cut graphs | `F`, `disSum`, `disGraphs` | 8.1, 11.1 | yes; `F`, `pdf` are `limUnder`, meaningful only with `FiniteFor` |
| Regions `{A, H}` | `IsRegion` (`DISFact/Regions/Region.lean:107`) | 5.8, 11.2 | yes; no soft or jet subgraph |
| Approximator `T_R` | `approx`, `approxTerm` | (8.68), 10.4.2, (11.5) | partly: acts on symbolic terms, five switches |
| `C_R`, remainder | `subtractionTerm`, `remainder` | (10.3)-(10.5) | literally |
| Remainder suppressed | `remainder_bound` from H4, H5 | 10.7 | yes, but the bounds are assumed |
| UV mismatch | [R.15a.3], [R.15a.3.E] | none | no (C1) |
| Split of `F` | `F_eq_remainder_add_regionTerms` | (10.1) | with the extra terms of C1 |
| K gluon to Wilson line | `OrderOne.evalD_adjacent_eq_wilson` (`A/OrderOneWardMatch.lean:164`) | 11.3 | yes at `k = 1`; not in `Ward/` |
| Region terms = `C ⊗ f` | `tendsto_sum_regionTermValue` (open, `k = 2`) | (8.81), 11.3 | yes |
| Coefficient from massless partonic targets | `coeff`, `coeffEpsPairing` | 9.6, (9.33) | yes, through a choice |
| Renormalized PDF | `pdfRenEps`, `pdf` | 8.3, (7.40) | yes |

**Deviations and whether a reader is told**

| Point | Deviation | Written down? |
|---|---|---|
| Soft region, final-state jets | no such regions; their cancellation over cuts is inside H4, H5 and `dis_finite` | half: blueprint "Purpose" says soft exchanges cancel; H4 row does not say that jets and soft are assumed away |
| Glauber | not discussed separately; same as above | same |
| Local averaging in `x`, (11.2) | the theorem is pointwise in `x`, paid for by Hölder continuity in H3 | yes, H3 docstring and blueprint |
| Contour deformation | not done | no, docstring says the opposite (C5) |
| UV of the remainder | integrand subtraction plus compensator | only in [G.35], not that it dominates the proof (C1) |
| Hard kinematics | `k̂⁺` from the cut hard state, massless; the tail `k⁻ ≤ −q⁻` goes to the remainder | docstrings [RG.11.d13], [R.15] only |
| Error estimates | one `min((λ*/Q)^a, (m/λ*)^b)` instead of the factors (10.80) | yes, module docstring; "(10.80)" at `DISFact/Regions/Hypotheses.lean:240` is the degradation factor, not the hard bound |
| Dimensional regularization | only transverse momenta continued, target legs in 4-d | yes |

## 5. Outdated or wrong text

| Where | Says | Now |
|---|---|---|
| `Main.lean:22` | [R.15] (sorry) | proved, no `sorryAx` |
| `Main.lean:23` | formula of [R.15] | add `L Q` and the non-`Keep` sum |
| `Main.lean:24-25` | P3 through [P3.A] | through [I.4] |
| `Main.lean:26` | Collins §10.8 | (10.4), §10.1.4 |
| `Main.lean:29-30`, blueprint P4 row | P1 not yet used by P4 | true for `Ward/`, but P4 at `k = 1` proves its own Ward step |
| `Main.lean:119-121` | "unproved [R.15], [P4], [P5.1.h2] and the TODO-defs" | only [P4] |
| `Main.lean:142-143` | graph values and approximator are TODO-defs | have bodies |
| `blueprint.md:120` (end) | waits for graph values and A.1 | waits for R.15c, H4/H5 of the witness |
| `README.md:88` | finiteness inside `Valid` | in `FiniteFor`, per target |
| `README.md:89` | H3 decay in `k⁻P⁺ + k_T²` | in `\|k²\|` and `k_T²`; Hölder and spacelike clauses missing |
| `README.md:151-154` | 249 proved, 13 sorry, 11 TODO-def | about 13.5k declarations, 9 with own `sorry`, none a definition |
| `PROGRESS.md:11-13, 17` | P3 and W.1 conditional; P5.V waits on G.34-G.36, A.1 | P3 is axiom-clean; W.1 is still conditional |
| `CLAUDE.md:108`, `Graphs/CLAUDE.md:4`, `AGENTS.md:41` | GraphExpr 186-190 KB | 351 KB, 6.2k lines |
| `Assembly/CLAUDE.md:3` | "all small: 7, 41, 27, 8 declarations" | Assembly has 526 files, its INDEX is 1.1 MB |
| `Assembly/CLAUDE.md:6, 22, 27`, `Regions/CLAUDE.md:7`, `Graphs/CLAUDE.md:24`, `Ward/WardIdentity.lean:14` | `coeff`, `approx`, `regionScale`, evaluator are TODO-defs; Ward identity not needed at one loop | defined; needed at `k = 1`, 2 |
| `DimReg/OpenTasks.lean:131`, `A/Factorize.lean:242, 617` | (TODO) | proved |
| tag "TODO-def" on [G.34], [G.35], [G.36], [GE.14], [GE.15] | body is `sorry` (definition of the tag in `CLAUDE.md`) | complete bodies with limited scope; use "**partial scope**" |

The paper outline (PR #17, `docs/paper/outline.md`, last updated 2026-12-04) lists R.15 as sorry and TODO-defs as conditions, and misses H5 `dimReg`; rewrite its status tables before use. I only grepped it.

## 6. Proposals

| # | Proposal | Size | Frozen statements? |
|---|---|---|---|
| 1 | Fix section 5 and the docstrings of C1, C3, C5, C7, C8 (closes #88) | 1 run, docs | docstrings only; blueprint rows of C2 need the lead |
| 2 | `docs/readers-guide.md` (below) with the glossary | 1-2 runs, ~250 lines | no |
| 3 | Explicit-coefficient corollary (C4) | 1 run after P4.h16 | new statement |
| 4 | Subfolders of `Assembly/`: `Born`, `OrderOne`, `UV/Vertex`, `UV/Struck`, `UV/FourQuark`, `HardKernel`, `OrderTwo`, `Witness`, `Relabel` | 1-2 runs, `git mv` and imports; do it when few PRs are open | no; module names change |
| 5 | Split `GraphExpr.lean` (#92): the section markers at 48, 1572, 1829, 3507, 3613, 4106, 4933, 5751 give the cuts | 1-2 runs; check `private` and `local` items | no, if names stay |
| 6 | In `GraphExpr`, separate the 3.3k lines of definitions in the statement cone from lemmas; reviewers read only the first | with 5 | no |
| 7 | Move P5.V and `Witness*` imports out of Main's closure (own file for P5.V) | small | moves a main theorem: ask |
| 8 | Script that prints the statement cone and the exclusive cost per input (from `revC/`) into CI | small | no |
| 9 | Name the factorized sum and use `powerScale` in P5.1, P5.F, P5, P5.1a | small | yes, statement text; `rfl` lemma instead avoids it |

**Reader's guide, order of reading**
1. *What is claimed*: `dis_factorization_oneLoop`, `StructFn`, `StructFn.weight`, `Parton`, `conv`, `CoeffFn`, `powerScale`.
2. *What is assumed*: `TargetSubgraph`, `CollinearScaling` (H3), `MSbarScheme.Valid` (H2), `FiniteFor` (H1), `LeadingRegions.InclusiveDIS` (H4), `ApproximatorBounds` (H5) with `dimReg`; what each excludes; the gluon scope.
3. *What is computed*: `CutGraph`, `disGraphs`, `pdfGraphs`, `disGraphValue`, `disIntegrand`, `pdfGraphValue`, `radialDimReg`; `F`, `pdf`, `coeff`.
4. *The argument*: `IsRegion`, `approx`, `subtractionTerm`, `remainder`, `remainder_bound`, `F_eq_remainder_add_regionTerms`, `tendsto_sum_regionTermValue`, `oneLoop_bound_of_R15_P4_P3`.
5. *Checks*: `radialDimReg_wilsonAxioms`, `born_check`, tree PDF (`GE.pdfTreeLabellings_value`), `isCoeffLimit_coeff_one`.
6. *Where we differ from Collins*: the table in section 4.

**Glossary** (suggested plain names in brackets; as aliases, not renamings, since the names are frozen)

| Lean | Collins |
|---|---|
| `T.amp` | `B` in (8.67), legs with full propagators |
| `approx T Γ R x Q` | `T_R` |
| `regionTerm` / `regionTermValue` | `C_R Γ` in 4-d / in dim reg with PDF renormalization, 10.1.4 |
| `regionRemainder` | `r(Γ)`, (10.5) |
| `R ≤ R'` | same order; `A(R') ⊆ A(R)` |
| `.kGluon` | K gluon, (11.5) |
| `ren.Z j a b` | PDF renormalization kernel, 8.3 |
| `pdf ren T k a μf μr` | `f_{a/T}(ξ; μ_f)`, order `g_s^k` |
| `coeff ren j i a` | `C⁽ʲ⁾`, for F₂ over `z` (8.83b, B120) |
| `msbarFactor` | `S_ε`, (3.18) |
| `Keep Γ` [`LeadingTwistTarget`] | at most one quark-like target leg on each side |
| `remainderUVValueD` [`uvSchemeMismatch`] | no counterpart |
| `hardPlus`, `onShellHard` | `k̂⁺` in `H` |
| `accuracyWeight` | error estimate after subtractions, 10.7 |

## 7. Stale issues

| Issue | Frozen statement on main? | `sorryAx` | Verdict |
|---|---|---|---|
| #39 P0b | identical (`DimReg/OpenTasks.lean:132`) | none | **done, close**; drop "(TODO)" at :131 |
| #74 GE.E33ab/ac | identical; full names `DISFact.GE.…` (`G/TreePdfCollins.lean:1829`, `:2065`) | none | **done, close** |
| #83 R.15a.3 | **changed with approval** (`A/Factorize.lean:99`): `ξ = 1`, `Keep` graphs only, limit `L Q` instead of 0; the rest is [R.15a.3.E], also proved | none | **done for the restated theorem, close** with a note on the changes; the issue text is not what is proved |
| #85 | R.5a docstring corrected (`Renorm/MSbar.lean:128-133`). Kernel estimates exist for quarks (`exists_hardLimit_bound`, `conv_chooseCoeff_eq`, Hölder PDFs) | none in `conv_coeff_one_treePdf` | **mostly done**; close when P4.h16 uses them |
| #86 | witness, regularity and agreement lemmas as asked (`A/OneLoopCoeff.lean`), used at `Main.lean:122`. [P5.1.h2] is proved from the all-order [A.3], which is itself proved | none | **done, close** |
| #87 | not done: [I.4] and [P3.A.1] still repeat the proof; [I.4] is not in `RemainderAbstract.lean` | none | **open**, small (~30 lines) |
| #88 | half: the PROGRESS row of [R.15] is right (proved); the map and the proof comment in `Main.lean` still call it a sorry (section 5) | | **open**, do with proposal 1 |

## Known, not repeated
Four copies of the conclusion, abstract against region versions of P3.A, sign device σ, H4/H5 binder block, junk values of `F`/`pdf`: `NOTES/review-2026-12-06-readability.md` items 3, 4, 6, 8, 17. One-loop limits: #47-#60. GraphExpr size: #92. Gluon scope: #288, plan-gluon-channel. Coefficient at `ε = 0`: B170.

## Not read
Proof bodies of the UV, cat's-ears and hard-kernel files (only headers, signatures and dependencies); most of `GraphExpr.lean`; `Ward/` beyond headers; design notes; PR #17 in full. H4/H5 satisfiability and beyond-one-loop physics are left to the other reviews. Savings and run counts are estimates.
