# Study: what the gluon channel changes in the code (k = 2, `γ* g → q q̄`, gluon PDF at g⁰)

2026-12-27, branch `lead/gluon-study` (= origin/main 1a2b028). No Lean changed, nothing built. Physics and numerics: `NOTES/study-gluon-physics.md` (other agent, not read: it did not exist when this was written).
Labels: **[L]** read in Lean, **[D]** deduced from the definitions, **[S]** output of `scripts/p4_k2_classify.py 2 --full-blob`, **[P]** paper argument, not checked, **[?]** unknown.
`GraphExpr` = `Graphs/GraphExpr.lean`, `Approx` = `Regions/Approximator.lean`, `FR` = `Graphs/FeynmanRules.lean`; all paths below `DISFact/`.
Graph names: `x`, `y` the two `qqg` vertices (left, right), `c`, `c'` the currents (left, right), `T` the target. "Ladder" = `gluonLadder`, "box" = `gluonBox`.

## Summary
1. The quark results do not depend on the gluon graphs being dropped, except the class sum [P4.h10.s] and its two inputs (section 3). Nothing on main is inconsistent, but for a target with gluon pairs the main theorem is vacuous today (section 2).
2. Switching the evaluator on is not enough. Three definitions of the gluon approximator are wrong as written: the sign of the pair factor, the nested term, and the polarization average (I1, I2, I4). Nobody saw this because every term that uses them is 0 in `d` dimensions.
3. In Feynman gauge the components `A⁺` of a gluon pair break H5 graph by graph, and break [P4] (I3). This needs a decision about H3 or about the evaluator.
4. Recommendation: additive branches in the existing evaluator, after [P4] at k = 2 is finished for quarks. About 6,000 lines, 24 agent runs (section 7).

## 1. Definitions that change

"Lead" = hypothesis, main theorem or approved definition: needs the project lead. "TODO-def" = extension of [GE.15] in the pattern of B60/B85 (0 → value), still to be listed old → new. "Internal" = helper.

### 1a. DIS graphs with gluon target legs, `d` dimensions

| Definition | Old | New | Who |
|---|---|---|---|
| [GE.E26g] `preIntegrandGD`, `GraphExpr:4781` | `| _, _ => 0` | `| _, _ => preIntegrandFus t H η d` | TODO-def |
| new [GE.E24f1] `fusionChain t` | — | `if t.kin.pdf.isNone ∧ no target leg is quark-like ∧ exactly 2 gluon legs, one per side then PartonicEval.fusionCycle Γ else none` | internal |
| new [GE.E26h] `preIntegrandFus` | — | below | TODO-def |

```
preIntegrandFus t H η d := match fusionChain t with
  | none => 0
  | some cyc => label * (1/(4π)) * (-1)^closedFermionLoops *
      ∑ σ ∈ tgtSpinOnly, (if gluon-projected t then [μT gL, μT gR ∈ {1,2}] else 1) *
        colorFactorD t σ * targetFactor tE σ H.loops vT *
        ((-ab.1) * tr (cycleMat .metric cyc μT) + ab.2 * tr (cycleMat .momenta cyc μT))
```
- `cycleMat` is `chainLineD` on the closed list with `tgtGluonReps.map (tgtGluonEntry μT)` ([GE.E24m], `GraphExpr:4029`), then `flatMatD` and `Matrix.trace`. [D]
- Reuse: `fusionCycle` [G.37.E18] (`Graphs/PartonicEval.lean:192`) and the pattern of `fusionPreIntegrand` [G.37.E20] (`:219`) are on main and tested in the partonic evaluator. `fusionCycle` lives downstream of `GraphExpr`: move it up. [L]
- `fusionCycle` accepts only `qqg` and `current` vertices, all on one cycle. So tadpoles, counterterm, `ggg` and quark-leg graphs keep their value. [L]
- **Colour**: `colorFactorD` [GE.E25] (`GraphExpr:4220`) is a product over vertices and lines and is already right for a closed loop (`tr tᵃtᵇ = ½ δᵃᵇ` after the sum over σ). No change. [D]
- **Sign**: `closedFermionLoops` [GE.E12b] (`:2907`) `= uncut + openReturns + loopReturns`. Ladder and box have one right-to-left step, so `loopReturns = 1 − 1 = 0` and the sign is `+1`: the loop sign and the sign of the cut antiquark numerator cancel, as the docstring of `fusionPreIntegrand` says. No change. [D]
- `hardShape` [GE.E27g] gives `.one` (one free loop, two target legs); `uvSubsOf` [GE.19a] gives `[]` (every line cycle crosses the cut). No change. [D]

### 1b. Region terms (approximators)

| Definition | Old | New | Who |
|---|---|---|---|
| [GE.E10c] `pairFactor`, gluon clause, `GraphExpr:2546` (4-d) | `(if μ=ν ∧ μ∈{1,2} then -1 else 0)/2 * (∑_{α∈{1,2}} L_L α * L_R α) * δ δ` | sign: `+1` for `-1` (I1). Recommended: no average (I4): `(if μ∈{1,2} then L_L μ else 0) * (if ν∈{1,2} then L_R ν else 0) * δ δ` | **Lead** (Q-I5 decided the average) |
| [RG.11.d8] `approxTerm`, case `[], []`, `Approx:204` | `if t.pairProj.isEmpty then ∑ gl gr, … else single (kGluonsExcept A ∅ t₁) 1` | `if no gluon projection in t.pairProj then ∑ gl gr, single {kGluonsExcept A {pair gl, pair gr} t₁ with pairProj := .gluon gl gr :: t.pairProj} 1 else …` (I2) | **Lead** (B65 (n) decided the old text) |
| [RG.11.d7] `addPair`, `Approx:104` | adds only to an empty list | unchanged for quarks; the gluon case above no longer uses it | with the row above |
| [GE.E24u] `pairChain`, `GraphExpr:4488` | quark projections on an open chain | unchanged; the closed-cycle case goes to `preIntegrandFus` | — |
| new [GE.E24u′] projection on the cycle | — | quark projection `.quark hL hR` on the ladder (`A = {T,x,y}`): cut the cycle at both lines, value `tr(γ⁻/2 · hard piece) · tr(γ⁺/2 · collinear piece)`, no gluon line joins the pieces | TODO-def |
| [GE.7b6] `bfsSeed` / [GE.7b7] `quarkSeed`, `GraphExpr:204, 214` | one pass over quark lines off the target | first a pass over quark lines with an end at a photon vertex, then the old pass | **Lead** (B94 item 4), small |
| [GE.E14n] `hardCut`, `GraphExpr:3255`; [RG.11.d12] `targetLoop`, `Approx:146` | — | unchanged, if the routing is repaired | — |

- **Why the routing repairs `hardCut`** [D]: on the ladder the photon lines `x–c`, `c–c'`, `c'–y` are then tree lines and `x–y` is the chord, as in the quark ladder. The target momentum runs through `c–c'`, so `hardCut` is `c–c'` for all labellings. Today [S]: 37 of 60 labellings give the collinear line `x–y` for `A = {T,x,y}`; for `A = {T}` all 60 are good. This also makes [GE.E14v] `hardCutHasLT` false there, as B136 needs.
- Graphs with an open quark line keep their tree: their quark lines off the target form a forest, so all are tree lines in either order [D]. Only graphs with a closed quark loop change (fusion, tadpoles). Alternative B94 4 (B), `hardCut` depending on `A`, touches 17 files and the 72 files that use `approxTerm`; not recommended.
- Region list [RG.5] `IsRegion` (`Regions/Region.lean:107`): **no change if gluon pairs have no `A⁺`** (I3). Ladder: `{T}`, `{T,x,y}`; box: `{T}` ([P4.h10.a.d12] `contents`, `Assembly/OrderTwoRegions.lean:281`) [L].
- With `A⁺` allowed, the box has two more leading regions, `{T,x}` and `{T,y}` [P]: a collinear quark line `x–c'` crosses the cut and the other gluon attaches to the struck quark. `attach_not_cut` excludes them. They are the partners of the three unpaired PDF graphs of section 6.
- Several gluons on one side without a quark (Q-I8) do not occur at k ≤ 2: a DIS graph has no three gluon target legs, `IsDISBase.no_three_gluon_legs` (`Regions/TargetTop.lean:207`) [L].

### 1c. PDFs

| Definition | Old | New | Who |
|---|---|---|---|
| [GE.E26a] `pdfPreIntegrandD`, `GraphExpr:4280` | `| _, _ => 0` when `pdfChain t = none` | `| _, _ => pdfFusPre t H η d + gluonOpPre t H η d` | TODO-def |
| new [GE.E32f1] `pdfFusPre` (quark or antiquark operator, two gluon legs) | — | `label * (-1)^closedFermionLoops * eikLinesD * ∑ σ, colour * T.amp * tr (chainLineD path · pdfJunction s)`, the path from one operator through `y`, `x` to the other | TODO-def |
| new [GE.E32g1] `gluonOpPre` (gluon operator, order 0 only) | — | `label * eikLinesD * ∑ σ, colour * T.amp * gluonOperatorLinear (ξP⁺) k⁺ k⁺ e_μ⁺ e_ν⁺ k_T k_T e_μ e_ν` | TODO-def |
| [H2.d3a] `pdfFieldCt`, `Renorm/Hypotheses.lean:32` | `.gluon => 0` | unchanged at k ≤ 2 (it multiplies `C⁰_g = 0`) | — |

- `pdfFusPre`: same code as `closedPDFNumerator` [G.38.E6] (`Graphs/PartonicEval.lean:527`) with `T.amp` in place of `gluonDensity`. [L]
- `gluonOpPre`: `gluonOperatorLinear` [G.38.E1] (`:286`) is on main. On collinear transverse states it is `ξP⁺ Σ_j amp^{jj}`, so `f⁰_g(ξ) = ξP⁺ ∫dk⁻d²k_T/(2π)⁴ Σ_{j,a} amp^{jj}_{aa}` up to the evaluator's measure. [D]
- The Wilson line between gluon operators is adjoint, but the `eikonal` field has colour labels in the fundamental ([GE.E25] gives `δ` of `col3`). At order 0 the line only contributes `δᵃᵇ`, which needs its own colour rule for `pdfOp .gluon`: `colorFactorD` cannot be used as it is. [D]
- 4-d `opFactor` [GE.E13a] (`:3173`) has no gluon clause either. Not needed: PDF terms have 4-d value 0 ([GE.14]). [L]

### 1d. Counterterms

| Definition | Old | New | Who |
|---|---|---|---|
| [H2] `Valid` | no clause fixes `Z¹` (study-p4k2-kernel §1 proposes `Z_one` for quark–quark) | one more: `Z_one_qg : ∀ a, a ≠ .gluon → ∀ᶠ ε in 𝓝[≠] 0, ren.Z 1 a .gluon ε = FR.expectedZ1qg ε`, with `expectedZ1qg ε = ⟨0, 0, fun z => -msbarFactor ε/ε * P_qg z⟩` | **Lead** (H2) |
| [H1.fin] `FiniteFor.pdf_finite`, `Renorm/Hypotheses.lean:309` | all partons `a`, all `k ≤ K` | exclude `a = .gluon` for `1 ≤ k` (I5) | **Lead** (H1) |
| [GE.E33o] `pdfCtValueD`, `hardChain` [GE.E33c], `hardTerm` | quark attachments only | **no change** | — |
| [P4.d1.d7] `pdfCtTerm`, `Assembly/FactorizeRemainder.lean:102` | sums over all partons `b` | **no change** | — |

- [GE.E33o] is quark-only in the parton **entering `H`**. The parton `b` in the target may be a gluon, and `treePdfD` [GE.E33n] with `b = gluon` gets its value from 1c. At k = 2 the hard part of a counterterm term is `γ* q → q`, so no gluon attachment occurs. [L], [D]
- These terms cancel in the sum over regions, for every `T` and any value of `treePdfD`: [P4.d1.2] `sum_regionPdfCt_eq_zero` (`FactorizeRemainder.lean:505`). It works with expressions, so it survives. [D]

### 1e. The 4-d path
- `preIntegrand` [GE.E13] (`GraphExpr:3199`), `termEval`, `disIntegrand`: complete for gluon legs, since they are products over all vertices and lines. No change to the exact graph. [L]
- Region terms and `regionRemainder` change only through `pairFactor`, `approxTerm` and the routing (1b). These three change H4 and H5 for gluon targets, because both are stated with `regionRemainder`. The text of H4/H5 stays the same.

## 2. Today's theorem and the gluon graphs

| Step | What happens to a gluon graph today | |
|---|---|---|
| `F` | contributes 0 (`evalD_gluonTarget`, `Assembly/OrderTwoScope.lean:218`) | [L] |
| region terms in [P4] | 0; right side: `C¹_g ≠ 0` times `f⁰_g = 0` (`pdfBare_zero_gluon`, #281) | [L] |
| `Keep` (`Assembly/CtKeep.lean:19`) | true: it only counts quark-like legs. The graph is in the `Keep` sums with UV value 0, as `uvSubs = []` | [D] |
| 4-d remainder in [R.15], [P3] | nonzero in general | [D] |
| [P3] `remainder_bound` | uses only H4 and H5, for any graph; valid | [L] |
| [R.15] `F_eq_remainder_add_regionTerms` (`Factorize.lean:319`) | proved from H5 `dimReg` | [L] |

**The two paths meet in H5 `dimReg`.** `DimRegContinuityAt` (`Regions/Hypotheses.lean:204`) implies that the `d`-dimensional remainder, summed over cuts, tends to the 4-d remainder integral ([R.15a.1], see B60). For a gluon forward graph the first is 0 for every ε. So **H5 today says that the 4-d remainder integral of every gluon forward graph is 0 for large `Q`** [D].
- A target whose gluon pair gives a nonzero integral fails H5. So [R.15] and [P5.1] are true, but say nothing about such a target. There is no contradiction and no wrong proof. [D]
- Quark-only targets, the witness included, are not affected: the integrand is 0 because the amplitude is.
- **[R.15c.3]** `dimRegContinuity_gluon` (`Assembly/OpenTasks.lean:151`, `sorry`) has no H5 hypothesis. As evaluated today it is false for any H3 target with an integrable gluon remainder of nonzero integral [D]; that such a target exists is [P]. [R.15c] uses it, but the main theorem does not. Same pattern as B60. Do not work on it before the switch.
- After the switch, H5 becomes a real condition on gluon targets. It is then satisfiable only if I1–I4 are fixed.

**Proved only because the graphs are dropped:** `sum_regionTerm_two_eq_zero_or`, `sum_regionTerm_two_eq_classes` and `sum_regionTerm_two_eq_zero_of_not_class` (section 3), and [P4] on #281 through `pdfBare_zero_gluon`. They become false, not inconsistent.

## 3. Theorems on main

### False after the switch

| Theorem | File (lines) | Repair |
|---|---|---|
| `evalD_gluonTarget` [P4.h10.b.5] | `Assembly/OrderTwoScope.lean` (277) | delete |
| `evalD_eq_zero_of_offChain` [P4.h10.b.2], `evalD_eq_zero_of_skel` [P4.h10.b.3] | same | add "a target leg is a quark or antiquark". The tadpoles, their other use, have one |
| `sum_regionTerm_two_eq_zero_or` [P4.h10] | same | add ladder and box to `OrderTwoShape.live` (`:237`), one proof line each |
| `eq_of_mem_labellings_graph`, `liveClasses`, `sum_regionTerm_two_eq_classes` [P4.h10.s] | `Assembly/OrderTwoSum.lean` (468) | statement keeps its form; `liveShapes` grows by two, so its users get two more terms |
| `pdfBare_zero_gluon`, `pdfGraphValue_gluon_zero_eq_zero` | `Assembly/GluonTreePdf.lean` (174), only on `lead/p4-le2` | replace by `f⁰_g` = density formula |
| [P4.h15] as planned (`study-p4k2-kernel.md` §6) | not on main | gluon terms on both sides |

### New proof, same statement
- 18 files besides `GraphExpr` mention `preIntegrandGD`, and conclude 0 when all chains are `none`: `RegionMatPoly`, `BridgeGgg*` (4), `PairChainD`, `WitnessDimReg`, `UVCancelCatEarsFamilies`, `PartnerIdentityRegions`, `OrderOneCutRouting`, `RoutePreint`, `AssemblyBornRelabel`, `CtClassify`, `UVCatEarsCtFGEta`, `CtHandbagRelabelPair`, `UVCatEarsClosedLoop`, `UVCatEarsChange`, `OrderTwoScope`. One lemma `fusionChain_eq_none_of_quarkLeg` (also for `ct`, `ggg`) closes them. About 5 lines per place. [D]
- PDF side: 13 files mention `pdfChain`; the ones that use `none ⇒ 0` are `OrderOnePdf`, `OrderOnePdfVanish`, `OrderOneTargetOnlyScope`, `UVCatEarsChange` (order one has no two-gluon target with a quark operator) [D, not checked one by one].
- Routing: 10 files unfold `quarkSeed`/`bfsSeed`, mainly `QuarkFirst`, `RouteTree`, `WitnessStruckCoord` (7 places), `OrderTwoLadderValue`.
- `approxTerm`/`pairFactor` gluon clause: `RelabelTerm`, `BubblePairs`, `LowOrderBubbleColor`, `TargetTop`, `FactorizeRemainder`, `WitnessQuarkLoop`.
- Relabelling invariance of `evalD` (`Relabel*.lean`, about 4,500 lines): the new branches need their own lemmas. `fusionCycle` starts at the least half-edge, so the proof needs the cyclic trace. This is the largest repair. [D]

### Survive unchanged
- The classification `orderTwo_classification` [P4.h10.a] and `sum_region_eq_contents` [P4.h10.r]: gluon shapes and their regions are already in them. [L]
- [P3], [R.15] (statement and proof), [P5.1a], [P5.1]: independent of the evaluator. The sum over partons in [P5.1] already contains the gluon. [L]
- [A.1], [A.2]: `C⁰_g = 0` stays true. `coeff ren 1 i .gluon` is defined, but its value needs `Z_one_qg`. Without it a scheme may have no regular limit and [A.1g] then returns 0. [D]
- All quark kernels, UV cancellation [R.15a.3] and partner identities: values unchanged on graphs with a quark leg.

## 4. Hypotheses

### H3 `CollinearScaling` (`FR:277`)

| Needed for a gluon pair | Present clause | Enough? |
|---|---|---|
| `f⁰_g` finite for `ξ ≥ x` | `decay`: `(∏ j, |k⁺/P⁺|^(1-η)) * ‖amp‖ ≤ C * decayWeight N ks` for all leg lists | yes [D] |
| `k⁺` near 0 | with two legs `k⁺ = ξP⁺ ≥ xP⁺` by `support`, `conservation` and the cut | not reached [D] |
| Hölder at `k⁺ → xP⁺` | `holder` for all leg lists, on `InteriorConserving δ` | yes. `C¹_g` has no plus distribution, so for its convolution a bound is enough [P] |
| jump at `ξ = 1` | allowed | yes, with `lebesgueDR` (B136 (A)) [P] |
| final-state pinch | `spacelike` | yes [D] |
| one gluon at `k⁺ = 0` (`holder_gluon`), two (B134) | only with quark legs present | not needed for the pair |
| polarization | **nothing** | **no** (I3, I4) |
| colour | nothing | not needed: `H^{ab} ∝ δ^{ab}` |

**Missing clause** (option A of decision 1). Schematic, not compiled: `spins` has a dependent type. The contraction is the coefficient of [GE.E24m] `tgtGluonKEntry`:
```
/-- a target with gluon legs only has no `A⁺` component (physical polarization) -/
gluon_pair_plus : ∀ legs ks spins colors, (∀ j, (legs.get j).1 = .gluon) → ∀ i,
  ∑ μ, DiracModel4.g (cvec wilsonDir) (basisSlot μ) * T.amp legs ks (update spins i μ) colors = 0
```
- Field strength against potential: with this clause `F^{+j} = k⁺A^j` and the transverse projection of [GE.E10c] agrees with the operator. Without it they differ by `−k_T^j A⁺`, which is leading [P].
- Transversality `k_μ amp^{μ…} = 0` does not help: it does not remove `A⁺` in Feynman gauge [P].

**Witnesses.** `spacelikeQuarkTarget`, `gaussQuarkTarget`: `quarkPairWeight` is 0 on every list other than the quark pair (`Regions/Hypotheses.lean:947`), so the clause holds trivially [L]. `gaussTarget` has nonzero gluon pairs with values independent of the labels; whether it obeys the clause was not checked [?]. It proves only `CollinearScalingBase`, so **put the clause into `CollinearScaling`, not into the base** (as for `spacelike`). `toCollinearScaling` gets one more argument; `mulWeight` and `mulMomWeight` keep it when the weight does not depend on the spin of a gluon leg (to be stated).
No witness has a gluon density. [P5.V] stays true, but does not show that the gluon part has content. A `spacelikeGluonTarget` (weight `δ^{ij}δ^{ab}`, `i, j ∈ {1,2}`) would, at about 200 lines.

### H4, H5
Text unchanged. H4 is a statement about an envelope and has no gluon content. H5 is per **forward graph** and **pointwise** in the loop momenta. Both features are a problem for gluons (I3, I4) and none for quarks.

### H1
`dis_finite`: fusion with an off-shell target leg is finite in 4 dimensions, so it adds no pole [P]. `pdf_finite`: for a quark operator, `Z_qg ⊗ f⁰_g` must cancel the pole of the `{x,y}` ladder; true for the standard `Z_qg` [P]. For the gluon operator see I5.

## 5. #226 (`origin/codex/multiloop-g38`, 5d8cb3a, about 6,000 lines of `GluonPDF*`)
It covers the **partonic** gluon PDF at **order two** (gluon in gluon), mostly proofs that kernels vanish. The channel at k = 2 needs the **hadronic** gluon PDF at **order zero**. So it does not match, and nothing in it blocks us. Judged from docstrings, headers and signatures, not from the proofs.

| Part | Use |
|---|---|
| `Coupling*.lean` | already on main |
| `gluonOperatorLinear` [G.38.E1], `gluonDensity`, `closedPDFNumerator`, `fusionPreIntegrand` | already on main in `PartonicEval.lean`; these are what we need |
| `GluonPDFColor` (`adjointGenerator`, `wilsonEmission`, `contact`) | as is, once the gluon PDF at order ≥ 1 is wanted |
| `GluonPDF`, `Endpoint`, `Evaluator`, `Vertices`, `Density` (contact vertex in the graph basis, B44) | adapt later; changes [G.7], [G.16], [G.21], [G.26], so it touches every enumeration |
| `Sum`, `Numerator`, `Projected`, `RealSum`, `VirtualSum`, `CubicSum`, `TadpoleSum`, … | not needed: main has `| .gluon => 0` for gluon in gluon |
| `TargetGluonD.lean` | not part of it: B60, on main |

## 6. Graphs with gluon target legs at k ≤ 2

k = 0: no DIS graph; PDF: `pdfTree .gluon`. k = 1: one target gluon beside a quark pair, in scope since B60. No gluon-only DIS graph, since `target_cut` needs a leg on each side.

**DIS, k = 2** (up to relabelling, flavour, and the `[x n]` conjugations of the script) [S]

| Graph | Legs | Regions | Status |
|---|---|---|---|
| ladder (2: quark or antiquark struck) | g / g | `{T}`, `{T,x,y}` | fusion, 0 by scope |
| box (2: the two orientations) | g / g | `{T}` | fusion, 0 by scope |
| two gluons on the struck quark, same side or one per side | q g g / q̄ and mirror; q g / g q̄ | `{T}` | Wilson-line class, in scope |

- Both gluons on one side (`gg/–`): excluded by `target_cut`.
- **`ggg`**: no DIS graph with a region ([P4.h10.a.c4] `not_gluonic_of_region`, `OrderTwoClassify.lean:176`) [L]. At k = 2 a `ggg` vertex leaves one line to the only `qqg` vertex, so two target gluons fusing at it are a correction on a target leg, excluded by Q-TLEG [D]. The example graph of B85 is no longer in `disGraphs`. `ggg` plays no role in the gluon channel at k = 2.
- `ctQuark`, `ctCurrent` on a fusion graph have order 4. Fusion has no UV counterterm except `Z_qg`.

**Zero by colour**: none of the fusion graphs. The tadpoles (`tr tᵃ = 0`) have quark legs.

**PDF, quark operator, k = 2, legs g / g** [S]

| Graph | DIS partner | With `A⁺ = 0` |
|---|---|---|
| ladder, both gluons on the quark line, spectator cut | ladder, `{T,x,y}` | the only one left |
| 2 graphs: one gluon on the quark line, one on the Wilson line | none | 0 (eikonal vertex is `n·A`) |
| 1 graph: both gluons on Wilson lines | none | 0 |
| 1 graph `qqg + qqg` without support | none | 0 (support) |

The three unpaired graphs confirm B94 item 7. **Gluon operator**: order 0 one graph. Orders 1 and 2 multiply `C⁰_g = 0` and stay at 0 by scope.

## 7. Route and cost

| Route | For | Against |
|---|---|---|
| **(A) additive branches in [GE.15]** (sections 1a–1c), quark values untouched, **recommended** | one evaluator, main theorem unchanged, pattern of B60, B61, B85; the repair is local | the class sum and about 30 files need small repairs at once |
| (B) separate evaluator and separate gluon theorem | quark files untouched | `disSum`, `pdf`, `F`, H1, H4, H5 are defined with `evalD`, so all of them are duplicated; two theorems do not add up to a statement about a real target |
| (C) leave it; say in [P5.1] that the gluon channel is not included | free | one-loop DIS without fusion; the theorem says nothing about real targets |

The switch must be **one PR** for the DIS and PDF values: with only one side on, [P4] is false. Finish [P4] at k = 2 for quarks first (#281 and followers). The new definitions can be written and tested before that under names nobody uses yet.

Sizes are estimates from the length of the quark counterparts; one run is about 60 tool calls.

| ID | Content | Lines | Runs | Needs | Parallel |
|---|---|---|---|---|---|
| g.num | script test of the final definitions, transliterated (sign, `C¹_g`, `f⁰_g`, H5 per graph) | — | 1 | decisions | first |
| g.H | H3 clause, `Z_one_qg`, `pdf_finite`, witnesses | 180 | 1 | dec. 1, 3, 4 | yes |
| g.app | `pairFactor`, `approxTerm`, six files | 200 | 1 | dec. 1, 2 | yes |
| g.route | routing pass, ten files | 100 | 1 | dec. 5 | yes |
| g.dis | `fusionChain`, `preIntegrandFus`, projection on the cycle; unused names | 650 | 2.5 | g.num | yes |
| g.pdf | `pdfFusPre`, `gluonOpPre`; unused names | 400 | 2 | g.num, dec. 6 | yes |
| g.rel | relabelling invariance of the new branches (cyclic trace) | 700 | 2 | g.dis, g.pdf | yes |
| g.switch | connect; repair the `none ⇒ 0` files, `live`, class sum | 500 | 2 | all above, quark [P4] | **alone** |
| g.pdf0 | `f⁰_g` = density formula, integrability | 200 | 1 | g.pdf | yes |
| g.col | ladder `{T,x,y}` = `C⁰ ⊗` PDF ladder | 800 | 2 | g.dis, g.pdf | yes |
| g.nest | nested term = 0 (scaleless) | 300 | 1 | g.app, g.route | yes |
| g.hard | region `{T}` = kernel ⊗ `f⁰_g`, `Re ε < 0`, ladder and box, F₁ and F₂ | 900 | 3 | g.dis | yes, per graph |
| g.coeff | partonic fusion kernel in closed form, limit with `Z_qg` | 600 | 2 | g.H | yes |
| g.lim | `coeff ren 1 i .gluon` against `f⁰_g`, limit ε → 0 | 300 | 1 | g.coeff | yes |
| P4 | gluon terms in [P4.h15], [P4.h16] | 200 | 1 | all | alone |

Total about 6,000 lines and 24 runs. Critical path: decisions → g.num → g.dis → g.rel → g.switch → P4. Not included: a gluon witness (200 lines, 1 run) and [R.15c.3].

**Cheapest protection:** g.num first. I1 and I2 would have shown up in such a test and in no Lean proof, since H5 is a hypothesis: a wrong region term makes H5 false, and the theorem vacuous, without any error.

## Issues found, by severity

- **I1. Wrong sign of the gluon pair projection, 4-d.** [L], [D] `pairFactor` (`GraphExpr:2546`) is `−½ δ^{μν} Σ_α L_L(α) L_R(α)`. A target line is the identity (`gluonLineNum`, `:2346`), so an isotropic pair `a δ^{ij}` gives `−a Σ_i H^{ii}`; the exact graph gives `+a Σ_i H^{ii}`. The docstring multiplies `g_T/(d−2)` by the `−g_T` contraction; both must have the same sign. The remainder is then `Γ + T_{T}Γ`, and H5 fails for every such target.
- **I2. The nested gluon term uses K gluons.** [L], [D] For `T_{T}(C_{T,x,y} Γ)` the term already has a quark projection, so `approxTerm` marks both target gluons as K gluons and adds no gluon projection. The nested term then does not cancel the large-`l_T` growth of `C_{T,x,y}Γ`, and the 4-d remainder of the ladder is not integrable [P]. B65 (n) was decided for quark attachments.
- **I3. `A⁺` components of the gluon pair.** [P] In Feynman gauge a single fusion graph has terms `A⁺A⁺` larger than leading power by `Q²/m²`. They cancel only in the sum over the four graphs (Collins–Rogers 2008), but H5 is per forward graph. After the cancellation a leading term `−k_T^j A⁺` remains, which is in the PDF operator and not in [GE.E10c]. Also: [RG.5] misses two regions of the box, and three PDF graphs have no partner. So [P4], which assumes only H2, H3 and H1, would be false for such targets.
- **I4. Averaged polarization against pointwise H5.** [P] For `amp^{ij} ∝ k_T^i k_T^j − ½δ^{ij}k_T²` (linearly polarized gluons) the average drops a term that vanishes only after the angular integral over `l_T`. H5 `hard` is pointwise, so it fails. Projecting each gluon on transverse indices without the average repairs it; the angular integral then gives the same `C¹_g ⊗ f⁰_g`. Quarks do not have this problem.
- **I5. `pdf_finite` for the gluon operator, already today.** [L], [D] The gluon PDF at k = 2 is `0 + ρ^{−2ε} Σ_b Z_gb ⊗ f⁰_b`, and must be finite. So for a quark target `Z_gq ⊗ f⁰_q` must have no pole: the QCD value `Z_gq ∝ P_gq/ε` violates H1 whenever this convolution is nonzero. [P5.1] then holds only for schemes with an unphysical `Z_gq`. The gluon PDF at k = 2 is not used (`C⁰_g = 0`).
- **I6. `hardCut` on the ladder** picks the collinear quark in 37 of 60 labellings [S] (B136, B94 item 7).
- **I7. `Z_qg` is not fixed** by H2; `coeff ren 1 i .gluon` may be 0 by the default of [A.1g].
- **I8. [R.15c.3] is false as evaluated**, and H5 excludes gluon targets (section 2). The paper has to say so until the switch.
- **I9. The amplitude of a gluon pair has no written convention**: `FR:120–150` fixes order, sign and normalization only for quark and antiquark pairs. Index position (`amp` pairs with `γ(e_μ)`, `cvec` uses lowered components) and the factor of `f_g` are read off the code here, not decided.
- **I10.** The adjoint Wilson line has fundamental colour labels; harmless only at order 0 with its own rule.

## Decisions needed from the project lead

1. **`A⁺` of a gluon pair (I3).**
   (A) new H3 clause `gluon_pair_plus` (section 4): target pairs with physical polarization. Excludes covariant-gauge gluon targets from the theorem; today H5 excludes every target with a nonzero gluon remainder.
   (B) in all evaluators, replace `A^μ` of a gluon-only target by `A^μ − k^μ n·A/n·k`. No change of H3, `F` is the same by the abelian Ward identity (to be proved), but the integrand is no longer the plain Feynman rule.
   (C) H5 summed over the four graphs, two new regions, `F^{+j}` in the projection. Closest to Collins, by far the most work.
   **Recommendation: (A)** now. (B) can later remove the clause by one Ward-identity lemma.
2. **Gluon approximator (I1, I2, I4).** (A) transverse projection of each gluon without average, and the gluon projection added in nested terms. (B) only the sign and the nested term; then H3 also needs `amp^{ij} ∝ δ^{ij}`. **Recommendation: (A)**. Changes Q-I5 and B65 (n) for gluons only.
3. **`pdf_finite` for the gluon (I5).** (A) only `k = 0` for `a = .gluon`. H1 gets weaker, so the theorem gets stronger; the main theorem does not use the rest [D]. (B) evaluate the order-two gluon PDF: #226 and B44, large. **Recommendation: (A)**, independently of the gluon channel.
4. **`Z_one_qg` in H2 (I7).** (A) together with the pending `Z_one`. (B) as a hypothesis of [P4] and [P5.1]. **Recommendation: (A)**.
5. **Routing (I6).** (A) photon quark lines first in [GE.7b7]. (B) `hardCut` depending on `A`. **Recommendation: (A)**.
6. **Convention of the gluon pair (I9).** Proposed: `amp^{μν}_{ab}(k) = ∫d⁴z e^{ik·z}⟨P|A^ν_b(0) A^μ_a(z)|P⟩` with full propagators, contracted with the vertex as `Σ_μ amp^μ γ(e_μ)`, and `f_g` by Q7. **Recommendation:** decide after the physics study has checked sign and factor.
7. **Route and time.** **Recommendation:** route (A) of section 7, one switch PR after the quark part of [P4] at k = 2; g.num and the unused definitions can start now.
