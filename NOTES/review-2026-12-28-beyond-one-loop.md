# Review B: what breaks beyond one loop

Worktree `/home/user/DISFact-p3k2` at 2f93f78, 2026-12-28. No repository file changed, no build.
Confidence: **[L]** read in the Lean source, **[S]** script of this review, **[P]** paper argument, **[?]** suspected.
Scripts: `scripts/review/regions_k4.py` (own Python copy of the `IsDIS` and `IsRegion` clauses), `scripts/review/fusion_power.py` (Dirac traces, d = 4).

## Short answer
- Nothing found here makes `dis_factorization_oneLoop` false.
- The abstract parts (graph sets, labelling factor, subtraction recursion, coupling expansion, remainder argument) hold at every order.
- New: the **region definition [RG.5]** and the **per-graph form of H4/H5** fail at k = 4 for ordinary quark targets, not only for exotic ones. Deleting the `k ≤ 2` guards (#47) would make H4 and H5 jointly false, so P5 and P5.F would be vacuous for every target with a nonzero charge-weighted quark content.
- The H3 clause planned for the gluon channel (B145 (A), no `A⁺` for gluon-only targets) does not help there: the quark target radiates the `A⁺` gluon itself.

## Table

| # | Ingredient | Status | Fails first at | Fix | Size |
|---|---|---|---|---|---|
| 1a | `disGraphs`, `pdfGraphs`, finiteness, factor `1/(nV! nH!)` | general [L] | — | — | — |
| 1b | `NoTargetLegCorrection` [G.20c] | general as a graph condition; I found no double counting [P] | — | — | — |
| 1c | ghost, `gggg`, closed quark loops, counterterm vertices other than `ctQuark`, `ctCurrent` | definition: value 0 in the d-dim evaluator | k = 3 | known #50, #292 | large |
| 2a | `termEvalD`: `hardShape = .other` gives 0 (`GraphExpr.lean:5748`) | definition: 0 for two hard loops | k = 4 | known #50 | large |
| 2b | `partonicDISValue`, `partonicPDFValue`: 0 above order two (`PartonicValues.lean:32,61`) | definition: wrong value | k = 4 | known, A02 of #307 | large |
| 2c | `struckLines` empty unless `gPower = 2`, residue sums only at `k = 2` | definition | k = 3 | known, A02 | medium |
| 2d | `F`, `pdf` by `limUnder` | general under H1 [L] | — | — | — |
| 2e | `chooseCoeff`: 0 if no limit exists (`Coefficient.lean:83`) | silent, regular by construction | k = 4 | known, G10 of #307 | — |
| 3a | recursion, region order, remainder identity | general for any finite poset [L] | — | — | — |
| 3b | `IsRegion.target_one_quark` | **statement wrong** | k = 4 | **B-1** | small + lemma repairs |
| 3c | `IsRegion.attach_not_cut`; `Region` as a vertex set | **statement wrong** | k = 4 (k = 2 with `A⁺` gluon pairs, known) | **B-2** | medium to large |
| 3d | gluon projection of `approxTerm`, `pairFactor` | **definition wrong** for gluons radiated by quarks | k = 4 | **B-3** | medium |
| 3e | `addPair` / `sharesEnd` | justified at order two only | k = 4 [?] | **B-6** | check first |
| 3f | `uvSub` | one-loop only | k = 3 | known #49 | large |
| 3g | `pdfCtTerm`: only `Z^(m)` with `couplingPow m m`, tree density | wrong as a renormalized approximator, harmless while [P4.d1.2] makes the sum 0 | k = 4 | known (A02); see B-1 | — |
| 4a | `couplingPow`, `couplingZa`, `pdfRenEps` | general; first off-diagonal term checked by hand [P] | — | — | — |
| 4b | `pdfBare`: field term only at `k = 2` | definition | k = 3 | known B152, #292 | medium |
| 4c | `coeffEpsPairing` | definition | k = 4 | known B170 | medium |
| 4d | `Valid`: fixes only the quark block of `Z^(1)`, `δ₁ = δ₂` only at j = 1 | too weak for P4 | k = 3 (gluon entries), k = 4 (`Z^(2)`) | known: plan-gluon-channel D3, E01 and E08 of #307 | small once decided |
| 5a | H1 `FiniteFor T K` | right form; with the present zeros it fixes wrong counterterms | k = 4 | **B-5** | none until 2a is done |
| 5b | H2 | satisfiable at every order [P] | — | — | — |
| 5c | H3 | satisfiable; may lack Slavnov–Taylor input | k = 3 | known #321 | — |
| 5d | H4, H5 per forward graph | **false** at k = 4 once the guards go | k = 4 | **B-4** | statement change |
| 6 | gauge | one-loop identity in [G.34a]; ξ ≠ 1 open | k = 3 | known #55, #57 | large |
| 7a | charge weights, singlet, two different photon flavours | general: `C` is indexed by the parton, `currents` allows `f ≠ f'` [L] | — | — | — |
| 7b | quark–gluon mixing in `pdfRenEps` and in the theorem | general [L]; needs the gluon PDF | — | known B138, #288 | large |

## New findings

### B-1 MAJOR. `target_one_quark` removes leading regions from k = 4 on
- **Code:** `Regions/Region.lean:117`: at most one quark-like leg of `T` per side, whatever `A` is. Reason given: "extra collinear lines into `H` are power suppressed".
- **Problem:** the rule concerns lines from `A` into `H`, which `attach_one_quark` (same structure) already covers. A second quark leg of `T` may end inside `A`.
- **Example, k = 4:** active quark `T–c_L`, `c_R–T`. A spectator quark `T–x | y–T` crosses the cut. Gluon `x–a` attaches to the struck quark on the left, `y–b` on the right.
  With `A = {T,x,y}` one quark and one K gluon enter `H` on each side: the usual Wilson-line region. [S]: the graph passes the `IsDIS` clauses, `{T,x,y}` fails only `target_one_quark`, and the graph has no region.
- **Consequence:** the graph goes whole into the remainder although it is of leading power [P]. H5 then excludes every target with such four-quark amplitudes, that is, a hadron with a spectator quark.
- **k ≤ 2:** the clause is now redundant. Of 544 `IsDIS` pairings (nf = 2, one half-edge order per vertex) none loses a region through this clause alone [S]. Q-TLEG made it so; it was needed when B32 (g) was decided.
- **Fix:** drop the clause, keep `target_no_ghost`. About 15 files build the field; [RG.T8] `isRegion_target` uses it, and at `k ≤ 2` its conclusion then needs a separate proof.
  At k = 4 `{T}` is not a region of this graph, so the cancellation of the PDF counterterms [P4.d1.2] through a top region `{T}` no longer applies: `K_R` needs the rule of B32 option (c).
- **Confidence:** clause and graph [L, S]; leading power [P].

### B-2 MAJOR. Quark lines of the PDF that cross the cut at the operator have no DIS region, for quark targets too
- **Code:** `Region.lean:116` `attach_not_cut` forbids a cut quark line between `A` and `H`. `Region.lean:126` defines a region as a set of vertices.
- **Problem:** pure singlet, k = 4: target quark `T–x | y–T`, gluons `x–a`, `y–b`, and a closed quark loop through both photons.
  - Interference graph: antiquark collinear to the target, attached to `A` on one side and to the photon vertex on the other, plus a K gluon. `A = {T,x,y,a}` fails only `attach_not_cut` [S].
  - Squared graph: the collinear antiquark runs directly from `c_L` to `c_R`, with K gluons on both sides. No vertex set describes this.
- **Size [S]:** antiquark `κ_T` fixed, `Q = 10` to `10⁴`, divided by `Q²`: with region 40.3; without region −3.48 (interference, both orders) and 32.0 (squared). All three are constant in `Q`, so all are leading.
- **Known part:** the k = 2 case with a gluon-only target (`study-gluon-physics.md` section 3), removed there by D1. **New:** at k = 4 the gluon comes from the target quark, so D1 does not remove it. The PDF graph set contains the partners [P], so the two sides of P4 do not match.
- **Fix, two routes:** (a) regions as sets of lines, which touches every region proof; (b) use the Ward identity of the quark loop first and state regions for the sum over attachments. (b) also serves B-3 and B-4.
- **Confidence:** clauses [L, S], power [S], consequence for P4 [P].

### B-3 MAJOR. The gluon projection keeps the wrong tensor for a gluon radiated by a quark
- **Code:** `Approximator.lean:283` `approxTerm`, gluon case, with `GraphExpr.lean:2587` `pairFactor`: transverse `A^i A^j` only. D2 of `plan-gluon-channel.md` changes sign and average, but still uses `M^{ij}`, which is right only if `M^{+ν} = 0`.
- **Problem:** the leading gluon density is made of `G^{+j}`, i.e. `M̃^{ij} = M^{ij} − (k^i M^{+j} + k^j M^{i+})/k⁺ + k^i k^j M^{++}/(k⁺)²`.
- **Size [S]:** massless target quark, `ξ/ξ_quark = 0.625`: `Σ M̃^{jj} / Σ M^{jj} = 2.92`, independent of `Q`.
- **Consequence:** with D2 the `{T,x,y}` term of the pure singlet has the wrong leading coefficient at k = 4.
- **Fix:** write the projection with `M̃` from the start. For `M^{+ν} = 0` it equals D2, so the k = 2 plan is unchanged. The gluon PDF already uses the matching endpoint (B144).
- **Confidence:** [L, S]; effect on the summed graphs [P].

### B-4 MAJOR. H4 and H5 per forward graph are false at k = 4 for quark targets
- **Code:** `Regions/Hypotheses.lean:72` and `:258`–`:275`: every bound is for one forward graph `G`, summed over its cuts only.
- **Problem [S]:** pure singlet, hard fusion at fixed angle, averaged over the azimuth, photon projection `−g`. At `Q = 10³` graph `11` is `3.2·10⁷`, the sum over attachments is 3 to 270 depending on the angle. The single graph grows like `Q²`, the sum is constant (`Q = 10²` to `10⁴`).
  The only other cuts of this graph put the whole hard final state on one side of the photon and have no phase space [P], so the sum over cuts does not help. The transverse projection does not subtract the growing part.
- **Consequence:** the remainder of `G` grows like `Q²/m²`, while H4 + H5 give a power suppression for it (`remainder_isBigO_of_graph`). So H4 and H5 cannot both hold.
- **Collins** agrees: super-leading terms cancel only in the sum over graphs (p. 144, p. 315; section 11.2.3, p. 403: order `Q²` if all gluons are K gluons).
- **Known part:** Q10, #47, #48, #52 (level, guards, scales) and the same growth for a gluon target at k = 2. **New:** the grouping itself must change, for quark targets, at the first new even order.
- **Fix:** group by classes of forward graphs that differ in where the gluons attach to the hard part. P3 needs only a finite sum over classes, so its argument survives. Decide this in F01 of #307.
- **Confidence:** [L] for the form, [S] for the growth, [P] for the consequence.

### B-5 MINOR now, MAJOR if P5 is read as a statement about QCD. H1 at K ≥ 4 is a condition on incomplete sums
- **Code:** `FiniteFor.dis_finite` (`Renorm/Hypotheses.lean:316`) uses `disSum`, where two-loop graphs, `ctQQG`, `ctGluon` and ghosts have value 0, while graphs with `ctCurrent` do not.
- **Problem [P]:** the Born-type terms at k = 4 then need `2 δ₁^{(2)} + (δ₁^{(1)})²` to be free of poles. That fixes `δ₁^{(2)} = −(δ₁^{(1)})²/2`, which is not the QCD value.
- **Consequence:** `dis_factorization` and `dis_factorization_feynmanGauge` do not describe QCD today, even as conditional statements. Same mechanism as B138 at k = 2.
- **Fix:** none before the evaluator is complete; say so in the docstrings of [P5] and [P5.F] (2 lines each).
- **Confidence:** [P]; I did not follow each k = 4 counterterm graph through the evaluator.

### B-6 MINOR, to be checked. `addPair` with three nested regions
- **Code:** `Approximator.lean:132`: a new projection is dropped if it shares an end with *any* earlier one. The docstring justifies this for order two only.
- **Problem [?]:** a vertex correction inside a ladder has chains of three regions. The term then keeps the full Dirac matrix of the target at one place and a projected one elsewhere. That is the pattern that made H5 fail for the ladder in B137.
- **Fix:** test numerically on one k = 4 graph (vertex inside a ladder) with a target that has a `γ_T` component, before F04 of #307.

## Hypotheses at k = 3, 4
- **H1:** true for QCD with complete evaluators, the B152 factors and the gluon PDF. Not with today's definitions (B-5).
- **H2:** true for MS-bar QCD. It leaves `Z^(2)`, the gluon entries of `Z^(1)` and all QCD counterterms free up to pure poles. H1 for one target fixes only the combinations that this target sees.
- **H3:** can be met. Whether it suffices is open (#321).
- **H4, H5:** as written they say nothing for k ≥ 3. With the guards removed they contradict each other at k = 4 (B-4, also B-1 and B-2).
- **Together:** no all-order statement of joint satisfiability exists (#58), and with B-4 it could not be proved.

## What to change now, and what not

| Item | When | Why |
|---|---|---|
| B-3: write the gluon projection with `M̃` | **now**, together with D2 | D2 is not implemented yet; later the gluon-channel proofs would have to be redone |
| B-1: drop `target_one_quark` | next quiet moment; approval needed | no effect on regions at k ≤ 2, but about 15 files change. Can wait until #270 is merged |
| B170: regulated lower-order kernel | before any j = 2 work | must agree with `coeff` for j ≤ 1 |
| B-4: grouping in H4/H5 | decide now, implement after P5.1 | F01 and all k = 4 bounds depend on it; the k ≤ 2 form can stay as a special case |
| B-2: regions as line sets | **not now** | would invalidate all k = 2 region proofs; choose route (a) or (b) first |
| `pdfBare`, evaluators | after quark P4 at k = 2 | already decided (B152) |

## Known, not repeated
#47–#60, #292, #321; A02 inventory, E01, E08, F01, F02 and G01 of #307; B5, B6, B138, B144, B145, B148, B152, B170; Q10, Q12, Q13, Q14, Q18.

## Looked at, nothing found
- Labelling factor: each cut graph gets `1/|Aut|`, also with identical particles in the final state [P].
- `couplingPow 1 2 = c₁ r(1 − r)`: rederived from the bare-coupling relation, agrees.
- Outer quantifiers of [P5]: `C` before `T`, odd `k`, range of `j`, two photon flavours.

## Not read, not checked
- Most of `GraphExpr.lean` (only `termEvalD`, `pairFactor`, `struckLines`, `onShellInsertion`); for 1c, 2a, 2c and 3f I rely on docstrings and the A02 inventory.
- `cutMeasure`, `fwdMeasure`, routing at k ≥ 3; soft and Glauber regions; ξ ≠ 1.
- `scripts/review/regions_k4.py` is my own copy of the clauses, not run against Lean. `scripts/review/fusion_power.py` leaves out colour, charges and phase-space factors, and uses the `−g` photon projection only.
