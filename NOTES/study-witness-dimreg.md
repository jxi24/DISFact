# [P5.V] witness and [R.15c]: what is left, what is false (study C, 2026-12-26)

Labels: **[L]** Lean, **[D]** read off a definition, **[P]** paper, **[S]** script. No Lean source was changed and the evaluator was not run.

**Summary**
1. **[P5.V] is false as stated when all charges vanish** [D][P]: `th.charge` is unrestricted, and `F ren T 0 … ≠ 0` needs a charge (section 1).
2. **`FiniteFor.pdf_finite` fails for the witness at `ξ = 1`, `k = 2`** [P][S]: the density is nonzero at `k⁺ = P⁺`, so a pole `2/ε²` stays. Setting the witness to 0
   at `k⁺ = P⁺` (a null set) repairs it (section 2).
3. The other clauses look true. The H4/H5 clauses `integrable`, `collinear`, `hard` reduce to three integral bounds. For the struck line, vertex, interference and
   ladder these hold numerically, with a remainder `∼ (m/Q)^1` (section 4).
4. Struck line: the dim-reg value tends to the 4-d integral; closed form for both sides (section 5). Vertex and ladder: argued only, no `ε ≠ 0` test.
5. **[R.15c.3] looks false for some valid schemes** and is empty for the QCD kernel. [R.15c.4] is not provable from H3 by the known route; (PG) is needed (section 7).
6. Recommendation: witness-only route. [R.15c] gives `dimReg` only, so it would not finish [P5.V] (section 8).

Scripts: `scripts/study_c_pdf_endpoint.py`, `study_c_k2_remainder.py`, `study_c_struck_dimreg.py`.

## 1. Charges
- `QCDTheory.charge : Fin nf → ℝ` has no condition (`Graphs/Graph.lean:20`) [D]. Each photon vertex carries `charge f` (`Graphs/Model/Rules.lean:78`) [D].
- For `charge = 0` every order-zero DIS value is 0, so `F ren T 0 i x Q μr = 0` for every `T`, against the last clause of `oneLoop_hypotheses_nonvacuous` [P].
- Repair: hypothesis `(hf : th.charge f ≠ 0)`. This is a statement change, so it is the project lead's decision.

## 2. `pdf_finite` at `ξ = 1`
- `pdf_finite` asks for all `0 < ξ ≤ 1` (`Renorm/Hypotheses.lean:215`) [D]. The witness has `0 < k⁺ ≤ 1` in its support and does not depend on `k⁺` there
  ([L] `spacelikeQuarkTarget_amp_plus`, `WitnessStruckAmp.lean:15`), so its density at `ξ = 1` is not 0.
- At `ξ = 1` the real graphs need `k⁺ = 1 + l⁺` with `l⁺ > 0`: value 0. The virtual Wilson graphs stay, each with a double pole. `conv` at 1 gives only `δ`-part × `f⁰(1)`:
  a single pole.

| `ξ` | `ε² ×` bare at `ε = 1e-4` | `ε ×` bare | `[(1+z²)/(1−z)]₊ ⊗ f⁰` |
|---|---|---|---|
| 0.3 | 1e-4 | 1.29062 | 1.29062 |
| 0.7 | −1e-4 | −0.85127 | −0.85127 |
| 0.99 | −8e-4 | −7.71029 | −7.71029 |
| **1** | **1.9999** | diverges | — |

[S], units with `C_F` and the common factor dropped, closed forms of `b102_limit_and_loops.py` part 3 averaged over the witness. The `ε ×` column is the mean of `ε = ±1e-4`.
Control: `ξ = 0.7` without real graphs gives 1.9999.

| Repair | Changes |
|---|---|
| **(a, recommended)** witness amplitude 0 at `k⁺ = P⁺` (support `0 < k⁺ < 1`) | [H3.1.d4] on a null set; H3 proof (Hölder clause is interior only) and `spacelikeQuarkTarget_amp_plus` to adapt |
| (b) `pdf_finite` for `ξ < 1` | H1; users of [R.13] at `ξ = 1` to check |

With (a) every term at `ξ = 1` is 0 [P]. The same remark holds for every target: H1 excludes targets whose order-zero density is nonzero at `ξ = 1`.

## 3. Inventory
"zero classes" = other leg lists, tadpoles, closed loops, `ct` graphs. Only the four kept orderings matter at `k = 2` ([L] `kept_of_isDIS`).

| Clause | k = 0 | k = 1 | k = 2 zero classes | k = 2 struck | vertex, interference | ladder |
|---|---|---|---|---|---|---|
| H2 `Valid` | [L] `oneLoop_valid` (`Renorm/Vacuity.lean:126`), for every `P` and every `c` with the Ward relation | | | | | |
| H3 | [L] `spacelikeQuarkTarget_collinearScaling` (`SpacelikeWitness.lean:460`) | | | | | |
| density ≠ 0 | [L] `spacelikeQuarkTarget_treeQuarkDensity` (`:481`) | | | | | |
| `F ≠ 0` | open, short, needs charge ≠ 0 | | | | | |
| `se_finite` | [L] `quarkSelfEnergy_finite` (`SelfEnergy.lean:305`), for `c = −C_F` on `ctQuark` | | | | | |
| `pdf_finite` | open, easy | open, easy (0) | open | open, all quark PDF graphs together; **false at `ξ = 1`** | | |
| `dis_finite` | open, easy | open, easy (0) | open, easy | open | open | open |
| H5 `integrable` | pieces [L] (`WitnessDimReg.lean:1054–1518`), clause not stated | 0, not stated | 0, not stated | partly [L] | open | open |
| H4, H5 `collinear`, `hard` | open | 0, open | 0, open | open | open | open |
| H5 `dimReg` | [L] `…_lowOrder_of_forwardGraph` (`WitnessDimReg.lean:1641`) | [L] same | [L] `…_le_two_of_kept_orders` (`WitnessQuarkTargetLeg.lean:147`) | open | open | open |

Struck line, proved: classification, routing, all three cuts of `Γ` and `T_{T}Γ` reduced to kernels, cancellation of `1/δ²`, support edge (`norm_struck_three_cuts_le`,
`norm_struck_target_cuts_le`, `norm_struck_three_cuts_jump`, `integrableOn_struck_bound`), and the full kernel integral of `T_{T}Γ` at `P̂_T = 0` (`integrableOn_struckRegion`).
Missing: `Γ` outside the collinear region with its ray subtraction, joint integrability of the clause, power bounds, `ε → 0`.

## 4. H4 and H5: reduction and numbers
**Reduction** [P]. The envelope is ours to choose, and `λ*` is `Q` for the struck line and the handbag (only region `{T}`, which is maximal). Take
`E = max(|coll| (Q/λ*)^a, |max| (Q/λ*)^a, |rem| (λ*/m)^b)`. Then `collinear` and `hard` hold with `C = 1` where `λ* > 0`, and `envelope_bound` follows from power bounds on
`∫|coll| w₁`, `∫|max| w₁`, `∫|rem| w₂`, with `w₁ = min(1, (m/λ*)^b (Q/λ*)^a)`, `w₂ = min(1, (λ*/Q)^a (λ*/m)^b)`.

**Numbers** [S] `study_c_k2_remainder.py`: witness amplitude, `x = 0.3`, `a = b = 1/2`, `m = 1`, all six variables, both parts of the photon tensor, `uvSub` rays included.
The kernels agree with `b99_options_check.py` at 239 values to 3e-14. Error: spread of 4 seeds, 160,000 points in all.

| `Q²` | struck `∫∣rem∣` | vertex + interference | ladder | struck `∫∣coll∣w₁` | vertex | ladder |
|---|---|---|---|---|---|---|
| 1e2 | 19.8 (2%) | 27.7 (4%) | 27.7 (5%) | 46.9 | 59.5 | 64.9 |
| 1e4 | 1.96 (12%) | 3.46 (14%) | 3.82 (26%) | 39.9 | 62.9 | 21.8 |
| 1e6 | 0.151 (6%) | 0.247 (1%) | 0.209 (3%) | 21.4 | 37.8 | 6.19 |
| 1e7 | 0.0431 (5%) | 0.0770 (2%) | 0.0653 (5%) | 14.2 | 26.2 | 3.51 |
| 1e9 | 0.00439 (4%) | 0.00839 (6%) | 0.00684 (10%) | 5.86 | 11.3 | 1.14 |

- `∫|rem|` falls by 9.8, 9.2, 9.5 for `Q × 10` (last two rows): `p = 1`. `∫|rem| w₂ ≤ ∫|rem|`. `∫|max| w₁` agrees with `∫|coll| w₁` within 7 %.
- `∫|coll| w₁` rises or stays flat below `Q² ≈ 1e3–1e4` and then falls by 2.4, 2.3, 3.1 for `Q × 10`; expected `Q^{−1/2}` (3.16) times logs.
- Depth of the sampled log range (1e-2, 1e-4, 1e-6 below the scales, `Q² = 1e2`): `∫|rem|` 21.6, 23.9, 22.1 (struck); 26.6, 27.9, 28.0 (vertex); 28.7, 31.1, 30.0 (ladder),
  each within its error of 3–12 %. No corner is seen to diverge: soft, collinear, UV, endpoints `l⁻ → 0, k⁻, K⁻, q⁻`.
- Controls, same depths: virtual cuts dropped 854, 1862, 2988 (struck), 4206, 9272, 17000 (vertex); nested term dropped 743, 1145, 1574 (ladder). All detected.
- `k⁻ → 0` (B103) does no harm: `ψ(k⁻)² ∼ (k⁻)²`.
- **Condition for the ladder column:** the region terms `{T,x}`, `{T,y}` are left out. They are `0` only with B133 (A) (added by the lead).
- **Not in the script:** the bounded compensator term `πC b`; its cancellation between `Γ` and the region terms is argued only. One `x`, one pair `(a, b)`.
- **Discarded:** a first version computed `K⁺ = k⁺ − x` and showed a false floor of `∫|rem|` at `Q² ≥ 1e7` (rounding). The table is from the repaired version.

## 5. Struck line, `ε → 0`
Fixed `(k⁻, k_T)`, `y = l⁻/P⁻`, `δ = l_T − yP_T`, `Pm = 2P⁻(1 − k⁺_on)` the largest `P²` in the support, `−g` part of the photon tensor, `c = 16π²/P⁻` [P]:
- 4-d: real `cy θ(δ² < y(1−y)Pm)/δ²`, virtual `−cy/δ²`, ray `+cy/(l_T²+μ²)`, compensator `C = +cy`. Integral: `16π³ · ½ (ln(Pm/μ²) − 1)`.
- Dim reg: real `−(1−ε)/ε · …`, virtual 0, `uvSub` a pure pole. The limit is the same number, for `ε → 0` from both sides.
- `T_{T}Γ`: same with `P_T = 0`, `P⁻ = q⁻`, `Pm = 2q⁻(1−x)`.

| [S] `study_c_struck_dimreg.py` | 4-d quadrature | closed form | dim reg, mean of `ε = ±1e-4` | without `C` |
|---|---|---|---|---|
| `Γ`, `Q² = 10` | 175.97534 | 175.97527 | 175.9754 | −72.1 |
| `T_{T}Γ`, `Q² = 10` | 189.40838 | 189.40831 | 189.4084 | −58.6 |
| `Γ`, `Q² = 300` | 1032.10327 | 1032.10321 | 1032.1034 | 784.1 |
| `T_{T}Γ`, `Q² = 300` | 1033.07612 | 1033.07605 | 1033.0762 | 785.0 |

The dim-reg column uses the same formula in `ε` for the real cut as the paper argument; it is not the evaluator. The `P^μP^ν` part vanishes for this blob (`γ⁻γ⁻ = 0`) [P].

**Vertex, interference, ladder** [P], no numerical test at `ε ≠ 0`:
- At `Re ε < 0` the infrared integrals converge and the UV tails are scaleless, so they may be subtracted: `T_{T,x}` against `T_{T}T_{T,x}` (real cuts), rays (virtual cuts).
  The tail identity was tested on one integral: −4.26699716 on both sides at `ε = −0.6`; 5e-8 difference at `ε = −0.3`.
- The grouped integrand is then absolutely integrable near `ε = 0` on both sides, with the bounds of section 4 and a small power to spare. The identity theorem carries the
  equality to `ε > 0`.
- `D.integral` splits `l_T` into 2 fixed and `−2ε` extra dimensions. The measure `ρ^{−2ε−1}dρ` turns into a delta at `ε = 0`: integrate by parts once in `ρ` before dominating.
- **Main risk:** `limCont` is 0 for a term without a meromorphic continuation, so each single term needs one, although only the sum is finite.

## 6. Lemmas left for the witness route
`W` = repaired witness, `ren = oneLoop c P` with the QCD `c`, `P`. Sizes are guesses from the struck-line files (about 8,500 lines for the results listed in section 3);
a run is about 60 tool calls.

| ID (proposed) | Statement | Route, reuse | Lines | Runs | Needs |
|---|---|---|---|---|---|
| V0 | `W.amp = 0` at `k⁺ = P⁺`; H3 and density as before | weight `1_{k⁺<1}`, [H3.3] | 100–200 | 1 | decision 2 |
| V1 | `∃ Q > 0, F ren W 0 .F2 x Q μr ≠ 0` for one `x`, if `charge f ≠ 0` | `born_check` (`BornCheckLimit.lean:32`), `ε`-independence at order 0 | 150–300 | 1 | V0, decision 1 |
| V2 | For measurable `coll, max, rem` with the three bounds of section 4 on every `G`, `k ≤ 2`: `∃ hLR`, clauses `collinear`, `hard` | envelope of section 4; `{λ* = 0}` null (B13, not in Lean) | 400–700 | 2 | — |
| V3 | `k ≤ 1` and zero classes: summed integrand and remainder integrable, three bounds | `WitnessDimReg.lean:1054–1518`; zero terms as in `WitnessTadpole`, `WitnessQuarkLoop` | 600–1,000 | 3 | V2 |
| V4 | `Σ_i c_i limCont v_i ε = ∫ g ε` for small `ε ≠ 0`, if each `v_i` has a continuation, equality holds for `Re ε < 0` and `g` is dominated and holomorphic | uniqueness `IsLimCont.eq`; then `tendsto_sum_limUnder_integral_of_grouped` with a kernel constant in `η` | 200–350 | 1 | — |
| S1 | struck: `∫∣Γ∣ = O(Q^{b−p})`, `∫∣T_{T}Γ∣` same, `∫∣rem∣ = O((m/Q)^p log^N)` | section 5 kernels; `integrableOn_struck_bound`, `uvSubtractionRay_of_shifted` | 1,500–2,500 | 6–9 | V2 |
| S2 | struck: `dimReg` | closed form of the real cut; `dimRegContinuityAt_of_tendsto` | 900–1,500 | 4–5 | S1, V4 |
| L1 | ladder: kernels of `Γ, T_{T}, C, T_{T}C` from `termEval`, then the bounds | one cut, no `uvSub`; pattern of `WitnessStruckReal` | 2,000–3,000 | 8–11 | V2 |
| L2 | ladder: `dimReg` | tail identity, V4 | 1,000–1,500 | 4–6 | L1, V4 |
| X1 | vertex and interference (2 orderings): kernels, `R + V` bound, three bounds | as struck, three uncut lines; mirror by conjugation | 4,500–7,000 | 18–26 | V2 |
| X2 | vertex and interference: `dimReg` | V4; per-term continuation is the hard part | 2,000–3,000 | 8–11 | X1, V4 |
| F1 | `pdf_finite`, `k ≤ 2`, all partons, `0 < ξ ≤ 1` | one-loop kernel, [P4] PDF side | 1,500–2,500 | 6–9 | V0 |
| F2 | `dis_finite`, `k ≤ 2`, **every** `Q > 0` | exact terms of S2, L2, X2 plus UV values | 800–1,500 | 3–5 | S2, L2, X2 |
| A | assembly of `oneLoop_hypotheses_nonvacuous` | | 150–250 | 1 | all |

Total about 15,900–25,300 lines, 66–91 runs. In parallel: V0, V2, V4 first; then S, L, X, F1 are independent of each other.

**What can go wrong**
- F2: [R.15a.3], [P4] and the H5 clauses hold for large `Q` only, and [R.15a.3] takes `hfin` as a hypothesis although its `k = 2` counterterm step reads only `se_finite`
  (`UVCancelTwo.lean:165`). So `dis_finite` cannot be quoted from them; it needs a version for every `Q > 0` that assumes `se_finite` only.
- F1, gluon PDF of a quark target: I did not check whether the evaluator gives 0 or the QCD pole. `P` has to match it (`P` is ours to choose).
- `dimRegContinuity_spacelikeWitness_of_grouped_kernel` predates B102 (E). It still applies with a kernel constant in `η`, but its value hypothesis must come from V4.

## 7. General targets
**[R.15c.3]** (gluon-initiated)
- The `d`-dim value is 0 by scope: no quark leg at the target (B94-7, `design-p4-k2-class.md` sections 1, 2). The 4-d remainder is not 0 by definition: [GE.E13] sums over all indices [D].
- So the clause asks `∫ remainder = 0` for all large `Q`. The integral is linear in the amplitude with a nonzero kernel (power corrections), so it fails for a generic gluon pair [P].
- With the QCD kernel `P_{qg} ≠ 0`, `pdf_finite` fails for such a target (bare value 0, counterterm with a pole), and the statement is empty. `Valid` allows `P_{qg} = 0`;
  then H1 does not exclude the target. **Verdict: not trivially true; looks false for `P_{qg} = 0`.** No explicit target was built, `hLR` not checked.
- Consequence [P]: a target with a gluon-pair amplitude does not satisfy H1 and H5 together, so [P5.1] says nothing about the gluon channel until [GE.15] covers it.

**[R.15c.4]** (quark-initiated)

| Point | Is H3 with `hrem`, `hfin` enough? |
|---|---|
| region terms, `R + V` at `k̂⁺ = x` | yes: interior Hölder clause [P] |
| exact terms, `R + V` at `k⁺_on → P⁺` | no. Model: jump `w^a ρ(t e^{1/w})`, `w = 1 − k⁺_on`. Integrable at `ε = 0`; `∫dw w^a e^{ε/w}` diverges for `ε > 0`, so there is no continuation and `limCont` is 0. (PG) excludes it [P] |
| `k⁻ → 0`, `γ⁻` part (B103) | `hrem` with the Hölder clause forces that part to vanish at `k⁻ = 0` with a power; then harmless [P] |
| cat's ears and four-leg amplitudes | N1 form of B103/B105; `ε ≠ 0` argued there, not rechecked |

- The edge model is not a counterexample: the same junk 0 would leave poles in `disSum`, so `hfin` probably fails for it. Not decided.
- **Verdict:** plausible with (PG) of B77, on paper only; without (PG) no proof route is known. B103 N1e at `ε ≠ 0` is no longer an obstruction (B105 repair).

## 8. Recommendation
| | Witness only | General [R.15c] |
|---|---|---|
| gives | all clauses of [P5.V] | `dimReg` only; the other clauses of [P5.V] stay open |
| new hypotheses | none (repairs 1, 2) | (PG); [GE.15] extended to gluon pairs, or [R.15c.3] restricted |
| size | 16,000–25,000 lines | [R.15c.1] 2,450–4,000 (B77); [R.15c.4] at least S2 + L2 + X2 with (PG) bounds, plus cat's ears and several gluons: 10,000–20,000, very rough |

Witness only. [R.15c] is worth its cost only if dropping `dimReg` from H5 is a goal in itself. [P5.V] is not used by [P5.1], so it can wait for [P4] at `k = 2`, whose
PDF kernel F1 reuses.

**Decisions needed**
1. [P5.V]: add `th.charge f ≠ 0`.
2. Witness 0 at `k⁺ = P⁺` (a), or `pdf_finite` for `ξ < 1` (b). Recommended: (a).
3. [R.15c.3]: withdraw, or restrict until [GE.15] covers gluon pairs.
