## B61 progress sections, archived 2026-12-14

Verbatim copies of every "Progress (agent-…)" section of `NOTES/blockers/B61.md`
up to 2026-12-14, oldest first. Live state: `B61-p2j.md`, `B61-r15c1.md`; decisions stay in `B61.md`.

**Progress (agent-r15c1-proof, 2026-12-09), after decision (a).** Definitions in `GraphExpr.lean`
before [GE.E26b]: [GE.E24u] `pairChain` (term with exactly one quark pair projection on the two
target lines, either end of each line, either order: the chain [GE.E24] of the unprojected term),
[GE.E24v] `pairSpinFactor` (the spin part of the 4-d [GE.E10c], copied literally; colour `δ`s are in
[GE.E25]), [GE.E24w] `pairHardLineD` / [GE.E24x] `pairHardMatD` (the chain flat line without its two
target lines, reduced in `d` dimensions), [GE.E26c] `preIntegrandPPD` (as [GE.E26], with
`Σ_{u,v} M[u,v] · pairSpinFactor(sp[h_k ↦ u, pair h₀ ↦ v])`, `M = −a M^g + b M^{PP}`, exactly the
index contraction of [GE.13]). [GE.E26b] `preIntegrandMCD`: fallback `0` → [GE.E26c]. [GE.E24],
[GE.E24n], [GE.14] unchanged. Lemmas `Graphs/PairChainD.lean` ([GE.15.pp1]–[GE.15.pp8]); check
`Graphs/PairChainDExamples.lean`: the handbag region term `approxTerm {0} t` has `pairChain = some
[0, 2, 4]`. Removed (false after the change, helpers without users): [R.15a.3.h2]–[R.15a.3.h4],
[R.15a.3.h6], [R.15a.3.p2b], [GE.15.mc5]. [GE.15.mc4] re-proved. [R.15a.3.p2a] still holds.
- Not covered: gluon pair projections, several projections (nested `T_H C_R Γ` terms keep `d`-value
  `0`), projections on lines other than the target legs (collinear subgraphs larger than the
  target), pair-projected four-quark terms.
- New question Q-B61-ends: [RG.11.d8] stores the `H` ends, [GE.E10c] reads `A` ends, so the 4-d
  region term contracts `γ⁻/2` with `T.amp`. The `d`-dim code copies [GE.E10c], so `d` and 4-d
  agree either way under option (a) of that question.
- Decision needed: [R.15a.3.p2e] (TODO, helper of the proved [R.15a.3.p2]) says the UV value of a
  counterterm graph's remainder is its own value, i.e. its region terms total `0`; after (a) this is
  expected to be false (`ctCurrent` handbag: `δ₁ ×` projected Born). Options: (i) restate p2e as the
  sum over counterterm graphs, region terms included, and extend p2f/p2j (partner identity) to the
  projected terms; (ii) leave as is. Recommendation (i).
- Remaining for [R.15c.1]: the per-graph `ε → 0` limit at `k ≤ 1` for graph and region terms (tree:
  `d`-dim chain at `d = 4` equals the 4-d vertex/line product; [GE.E24v] is already 4-d), the
  reduction of [R.15a.d4] to one graph (above), and Q-B61-ends.

**Progress (agent-b61-ends, 2026-12-09), after the decisions above.**
- Q-B61-ends (a): [RG.11.d8] `approxTerm` now builds `addPair (.quark hl hr)` and
  `addPair (.gluon gl gr)` (the `A` ends). The `K`-gluon exclusion set stays
  `kGluonsExcept A {pair gl, pair gr}`: [RG.11.d6] marks `K`-gluons at the `H` ends
  (`h ∈ hardAttach`), so the set must name the `H` ends of the physical gluon's lines; with the
  `A` ends it would exclude nothing. [GE.15.ppx2] now reads `.quark 0 1`; [GE.15.ppx3] keeps the
  chain `[0, 2, 4]` ([GE.E24u] accepts either end).
- [R.15a.3.p2e], option (i), reasoning. For a counterterm graph every term has
  `termUVValueD = termEvalD` ([R.15a.d1b]), so `remainderUVValueD Γ = DR[Γ] − ∑_R DR[C_R Γ]`
  ([R.15a.3.p2l], proved). Per side, the `ctCurrent` handbag has one region (`A = {target}`;
  photon vertices are never in `A`), value `δ₁ · PB` (`PB` = projected Born term). The `ctQuark`
  partner has two regions: `A = {target}`, whose hard part sees `k̂ = (k̂⁺, 0, 0_T)` ([GE.E14m],
  `lsub`), so the insertion `k̸̂ (δ₂ k̸̂) = δ₂ k̂² = 0` and the value is `0`; and
  `A = {target, ctQuark}` (a region by [RG.5]), whose collinear factor is `−δ₂ k²/(k² + iη) ×` the
  target, so `−δ₂ · PB` after `η → 0` (dominated convergence with [H3], as in B54). The nested
  term `T_{target} C_{target,ctQuark} Γ` again puts the insertion in the hard part at `k̂`: `0`.
  With `δ₁ = δ₂` per flavor ([H2.w] in `ren.Valid`, available) the region terms cancel between
  partners, exactly like the graphs' own values. So the restated p2e is right. Multi-flavor
  (#107): [H2.w] is per flavor and the partners have the same flavor, so no extra hypothesis.
- **Gap (definitions, not hypotheses).** With the current `d`-dim code the second `ctQuark`
  region (`A = {target, ctQuark}`) has `d`-value `0`: its pair projection sits on the line
  `ctQuark → photon`, not on a target line, which [GE.E24u] does not cover ("Not covered" above).
  So until [GE.E24u]/[GE.E26c] cover projections on lines other than the target legs, the
  region-term half of [R.15a.3.p2j] (hence p2f's second conjunct) is false for the code
  (`ctCurrent` gives `δ₁ · PB`, its partner `0`). This is the next definition step of B61 (a); no
  statement change needed.
- Lean: new [R.15a.3.p2k] `regionValueD` (`∑_R DR[C_R Γ]`), [R.15a.3.p2l]
  `remainderUVValueD_ct_eq` (proved). p2e restated as `sum_ctGraphs_remainderUVValueD_eq_sum_evalD`
  (sum over the counterterm graphs; proved from p2l and p2f). p2f, p2h, p2i, p2j extended with
  the region-term conjuncts (still TODO). [R.15a.3.p2] statement unchanged, re-proved from p2e
  and p2f.

**Approved, not started (project lead, 2026-12-09):** extend [GE.E24u] `pairChain` / [GE.E26c]
`preIntegrandPPD` to pair projections on any attachment line, not only on target legs (collinear
subgraphs larger than the target, e.g. the region `A = {target, ctQuark}` of the `ctQuark` handbag,
which the region half of [R.15a.3.p2j] needs), and to nested / multi-projection terms where cheap.
Definition change under B61 option (a).

**Progress (agent-b61-pairext, 2026-12-11): extension to any attachment line (approved step above).**
- Definitions (`GraphExpr.lean`): [GE.E24u] `pairChain` now accepts (i) one quark projection on
  the target lines [GE.E24y] `pairOnTargets` (old scope) or (ii) quark projections on chain lines
  in the fermion-flow orientation of [GE.E10c] (`hL = h_a`, `pair hR = h_b`, `a < b`, [GE.E24y1]),
  strictly nested [GE.E24y2]/[GE.E24y3] `pairCuts`. [GE.E26c] `preIntegrandPPD`: case (i) →
  [GE.E26d] `preIntegrandPPT` (the old body, unchanged values); case (ii) → [GE.E26e]
  `preIntegrandPPN`: the chain factors [GE.E24f] split into pieces [GE.E24z2] (hard; middle
  collinear pieces `R·γ⁺/2·L·γ⁻/2`; outer `R·γ⁺/2·L` at the target labels), each reduced in `d`
  dimensions, value `tr(M_hard γ⁻/2) · ∏ tr(M_mid) · M_outer[a₀, b₀]` [GE.E24z4], summed over gluon
  choices with their coefficients. Projected lines sit on their `A` side (as `L_L`, `L_R` in
  [GE.E10c]); at `d = 4` this is the index contraction of [GE.14] with [GE.E10c].
- Covered now: `ctQuark` handbags, region `{target, ctQuark}` ([GE.15.pex3], [GE.15.pex6]); the
  `k = 1` target-gluon graph, region `{target, qqg}` ([GE.15.pex9], requested by the R.15c.1 agent,
  target gluon inside `A` enters by [GE.E24m]); strictly nested projections.
- Still `0`: gluon pair projections ([GE.15.pe4]; needs the hard part's two gluon labels and
  `g_T/(d−2)`, chains through a closed quark loop, outside [GE.E24]); pair-projected four-quark
  terms (outside [GE.E24], would need [GE.E24n] pieces); nested terms whose projections share a line
  (e.g. `T_{target} C_{target,ctQuark}` of the `ctQuark` handbag: both use the right target line;
  expected `0` physically, `k̸̂ k̸̂ = 0`); gluon choices with a Lorentz label shared between pieces
  ([GE.E24z3]; K-gluons have vector ends and are fine); antiquark-target projections off the target
  lines (reversed flow, new question Q-B61-antiq).
- Proved lemmas unaffected; [GE.15.pp5] proof adjusted, [GE.15.pp8] docstring updated. New lemmas
  [GE.15.pe1]–[GE.15.pe5] (`Graphs/PairChainNest.lean`).
- [R.15a.3.p2j] region half: still TODO. The `d`-definitions now give the `ctQuark` second region a
  nonzero value; the proof still needs the analytic route of B54 (per-pair identity at fixed `η`,
  dominated convergence with [H3], `δ₁ = δ₂`), the `η → 0` value of the `{target, ctQuark}` term
  (`−δ₂ ×` projected Born), the vanishing of the `{target}` region of the `ctQuark` graph
  (`k̸̂ k̸̂ = 0` in [GE.E26d]), and Q-B61-antiq for antiquark targets.

**Progress (agent-r15c1-limit, 2026-12-11), issue #80.**
- Reduction proved: [R.15c.1.h12] `dimRegContinuityAt_of_tendsto` (`Assembly/DimRegOneGraph.lean`):
  `∀ᶠ Q, Tendsto (ε ↦ ∑_s remainderValueDExt … ε) (𝓝[≠] 0) (𝓝 (∫ remainder))` implies [R.15a.d4]
  (one outer point `ν = δ_()`, integrand `c(ε)·(r²+1)^{−2}`, helpers [R.15c.1.h1]–[R.15c.1.h11]:
  rescaled admissibility data `RadialAdmissible.constMul`, `radialDR_constMul`, the reference value
  `refValue s = Ω_s DR_s[(r²+1)^{−2}]`, continuous and nonzero at `s = 2`). With [R.15a.1] this is an
  equivalence. [R.15c.1] now applies it; its one `sorry` is the limit itself. [R.15c.1.h13]
  `tendsto_sum_cuts_of_forall` splits that limit cut by cut (given each cut integrable).
- Regions of the `k ≤ 1` graphs (by hand from [RG.5]):
  - cat's ears, the two-chain `k = 1` graphs and the closed-loop family: on one side of the cut the
    target has two quark-like legs, so `target_one_quark` fails: no region, graph term only.
  - handbag: `A = {target}` only ([RG.ex3]); projection on the target legs (covered, #116).
  - one-chain `k = 1` with a target gluon at `V` (`qqg`): `A = {target}` and, when `V` sits on an
    uncut segment between the target and a photon vertex, also `A = {target, V}` (H = {L, R} joined
    by the cut line; one quark attachment per side: the line `V–L` (or `V–R`) and the other target
    leg). Its pair projection sits on the line `V–photon`, **not a target leg**: needs the
    pair-projection extension (branch agent-b61-pairext). Until then the `d`-value of that region
    term is `0` and the `k = 1` limit is false for the code, as in the `ctQuark` case above. Needed
    from the extension: [GE.E24u]/[GE.E26c] for one quark pair projection on an `A`–`H` quark line
    whose `A` end is a `qqg` vertex (the collinear part `T → V` then contributes `γ`-matrices and a
    target-gluon factor on the projected side; the hard part is the chain between the two `H` ends).
- Not proved (the actual `ε → 0` limit, per graph): both sides are
  `limUnder (η → 0⁺)` of loop integrals ([GE.15d] tree branch: `∫ termEvalDAt t false 0 0 ℓ η ε
  ∂pinMeasure`; [GE.14]: pointwise `limUnder η termEvalAt t ℓ η`, then `∫ ∂fwdMeasure`). Needed
  per term: (1) `termEvalDAt … ε → termEvalAt`-integrated-over-minus-components as `ε → 0` (chain at
  `d = 4` = 4-d vertex/line product, `ctCoeff`, `couplingFactor` → 1); (2) the relation between
  `pinMeasure (pinPlus t)` and `fwdMeasure G` after the cut sum; (3) exchange of `limUnder η` with
  `ε → 0` and with the outer integral (domination uniform in `η, ε`, from H3). Each is a separate
  multi-lemma task; none started. The closed-loop family needs the 4-d colour factor `Tr tᵃ = 0`
  (also not started).

**Progress (agent-p2j-ct, 2026-12-12), [R.15a.3.p2f] / [R.15a.3.p2j].**
- [R.15a.3.p2f] proved from [R.15a.3.p2h], [R.15a.3.p2i], [R.15a.3.p2j] (both conjuncts, region
  terms included): `Assembly/PartnerIdentityRegroup.lean` [R.15a.3.p2f.h1]–[h16]
  (`IsDIS.relabel`; the labelling classes of the four handbags lie in the summation set and are
  disjoint, told apart by the kind and side of the counterterm vertex; regrouping into
  `∑_f ∑_c |class| × value(rep)`).
- [R.15a.3.p2j] helpers (`Assembly/PartnerIdentity.lean`): [R.15a.3.p2j.h1]–[h3], each handbag has
  `nV! · nH!` labellings (no nontrivial automorphism), so `|class| × label factor = 1`.
- [R.15a.3.p2j] itself, [R.15a.3.p2h], [R.15a.3.p2i]: still TODO. What p2j still needs (B54 steps
  3–4, per side and per flavor): (1) `routing` of the four representatives and the base term's
  `hardShape = .tree` (by `decide` on the routing as in [GE.E33ab]); (2) the fixed-`η` chain identity
  `termEvalDAt(ctQuark) = −k²/(k² + iη) · termEvalDAt(ctCurrent)` (same `pinMeasure`, `cutJac`,
  target factor, colour factor; `ctCoeff`: `δ₂` vs `δ₁`, equal by [H2.w]); (3) integrability of the
  `ctCurrent` integrand from [H3] `hT`, then [R.15a.3.p2g] for the `η` limit; (4) region half: the
  `{target}` region of the `ctQuark` graph gives `0` in [GE.E26d] (`k̸̂ k̸̂ = 0`, `k̂² = 0`), the
  `{target, ctQuark}` region [GE.E26e] equals `−δ₂ ×` the projected Born term after `η → 0` (same
  dominated convergence), the nested term `0` (outside [GE.E24y3]); `ctCurrent`'s `{target}` region
  is `δ₁ ×` the projected Born term. (5) Antiquark targets: the representatives have a quark at
  target half-edge `0`; for `T` with an antiquark first leg the chain orientation changes
  (Q-B61-antiq (a), branch agent-antiq-flow), so steps (2) and (4) should be stated per target
  orientation after that branch lands; no statement change expected.

**Term by term (agent-r15c1-eps, 2026-12-12), issue #80.** File `Assembly/DimRegTermLimit.lean`.
- **Integrability gap: decided by agent, per-term route.** The `d`-side `evalD` is a sum of Bochner
  integrals term by term, so per-term integrability (at fixed `η`, uniformly) is needed for any
  proof; with it, per-cut integrability of the 4-d remainder follows and `hrem` (H5 `integrable` of
  the sum) is not used. Proved: [R.15c.1.h15] `tendsto_sum_cuts_of_terms` (summed limit from
  per-term `Integrable (termEval t)` and `termEvalD t − termUVValueD t → ∫ termEval t`),
  [R.15c.1.h19] `dimRegContinuityAt_of_terms` (= h12 + h15). [R.15c.1] now applies h19; its one
  `sorry` is the per-term statement for every term of `regionRemainderExpr` of every cut.
- **Swap of limits: proved abstractly.** [R.15c.1.h14] `tendsto_limUnder_integral_of_dominated`:
  `g ℓ η ε` dominated by one integrable `B` (for small `η > 0`, small `ε ≠ 0`, all `ℓ`), with
  `g ℓ η ε → G ℓ ε` (`η → 0⁺`, a.e.) and `G ℓ ε → g0 ℓ` (`ε → 0`, a.e.), gives `g0` integrable and
  `lim_η ∫ g → ∫ g0`. No finite-coefficient decomposition needed (it would only make `hε` easier:
  the `d`-dependence of [GE.E26] is through `photonWeight d` (rational, poles at `d = 2`) and the
  CDR words of the chain layer).
- **Tree terms.** [R.15c.1.h16]/[R.15c.1.h17]: for a DIS term (`pdfCt = none`, `kin.pdf = none`,
  no counterterm vertex, not an on-shell insertion) with `uvSub = []` and `hardShape = .tree`,
  `termEvalD − termUVValueD = μ^{ε·gPower} · lim_η ∫ termEvalDAt t false 0 0 ℓ η ε dℓ` (Lebesgue,
  `pinPlus_dis`) and `termEval t ℓ = lim_η termEvalAt t ℓ η`. [R.15c.1.h18] `tendsto_term_of_tree`:
  such a term (with `kin.μ ≠ 0`) satisfies the per-term statement given, for `termEvalDAt`,
  (a) a uniform integrable bound, (b) a.e. measurability, (c) pointwise `η → 0⁺` limits `G ℓ ε`,
  (d) `G ℓ ε → lim_η termEvalAt t ℓ η` as `ε → 0`.
- Region terms keep the route, `kin`, `uvSub`, `pdfCt` of the graph term: proved,
  [R.15c.1.h21] `regionRemainderExpr_support_fields` (via [R.15c.1.h20] `Subtraction.remainder_mem`
  and [RG.11.d13c]); [R.15c.1.h22] `tendsto_term_of_remainder_tree`: for a routed cut graph with
  `hasCt = false`, `uvSubsOf R = []`, `hardShape R = .tree`, `μr ≠ 0`, every remainder term that is
  not an on-shell insertion satisfies the per-term statement under (a)–(d) below.
  **Not proved yet:** (i) at `k ≤ 1` (graph facts, from the enumeration [RG.12b]): `routing Γ` is
  `some R`, `uvSubsOf R = []` (every loop meets the target, [GE.19a]), `hasCt = false`,
  `hardShape R = .tree`, no remainder term is an on-shell insertion; (ii) per shape, (a)–(d): (a) from H3 `decay` (and `holder` for the uncut hard
  propagator `1/((k+q)² + iη)` of the `k = 1` graphs under the target-leg `k⁻` integral, Plemelj);
  (d) needs the bridge "chain layer at `d = 4` = 4-d vertex/line product" ([GE.E26] vs [GE.E13])
  for the covered shapes, the main remaining work; (iii) the closed-quark-loop family (4-d colour
  factor `Tr tᵃ = 0`; its `d`-value is `0`, so (d) holds with `G = 0` once the 4-d value is `0`);
  (iv) antiquark targets wait for branch `agent-antiq-flow` (Q-B61-antiq (a)): h14–h19 do not
  depend on the target orientation; only (d) does.

**Progress (agent-antiq-flow, 2026-12-12): Q-B61-antiq (a) implemented.** [GE.E10c], [GE.E26d],
[GE.E24y1] read `.quark hL hR` in its fermion-flow orientation [GE.E10c.h1] (swap when `hL` is an
antiquark half-edge); [GE.E26e] follows through [GE.E24y1]. Quark-target values unchanged
([GE.15.pf1], [GE.15.pf4], [GE.15.pf6]); antiquark targets contract `tr(M γ⁻/2)` ([GE.15.pf7]);
antiquark-target projections off the target lines now reach [GE.E26e] ([GE.15.pf8]). The item
"antiquark-target projections off the target lines" of the "Still `0`" list above is resolved;
the other items there are unchanged.

**Progress (agent-r15c1-terms, 2026-12-12), issue #80.** New file `Assembly/DimRegLowOrder.lean`.
- Proved: [R.15c.1.h23] `regionRemainderExpr_eq_zero_of_routing_none` (no routing ⇒ remainder
  expression `0`); [R.15c.1.h24] `tendsto_term_of_onShell` (on-shell insertions: both sides `0`, so
  condition "no on-shell insertion" of h22 is no longer needed); [R.15c.1.h25]
  `hasCt_eq_false_of_lowOrder` (from [R.15a.3.p2d]); [R.15c.1.h26] `tendsto_term_lowOrder`
  (collects h23–h25); [R.15c.1.h27] `card_gPower_pos_le`
  (coupling-power count, base of the `k ≤ 1` enumeration; per vertex: [G.16a]
  `FGraph.gPower_kind_le`).
- [R.15c.1] now applies h19 and h26. Its one `sorry` has in context `routing Γ = some R`, the
  term's `route = R`, `kin = disKin …`, `uvSub = uvSubsOf R`, `pdfCt = none`, `hasCt = false`,
  `onShellInsertion = false`. Open: `uvSubsOf R = []` and `hardShape R = .tree` off the
  closed-quark-loop family, then (a)–(d) of h22 per shape, and the closed-loop family.
- **Graph facts: why not general yet.** `disGraphs nf k` contains every labelling, so a per-shape
  `decide` ([GE.E33ab]) needs relabel invariance of `routing`/`hardShape`/`uvSubsOf` (B31: the
  relabelling lemmas `RelabelValue.lean` cover `hardShape_tree_of_unrelabel`, but not `uvSubsOf`
  or the BFS routing itself). A general proof instead goes through conservation `cons_loop`: a loop
  `u` whose lines avoid the target and the cut has at each end vertex a second line with nonzero
  `loopCoeff · u`. Next lemma to prove: no `.selfEnergy` entry at `k ≤ 1` (its two lines share both
  end vertices, each end has a quark and a gluon half-edge, so by [G.7] `signature` it is `qqg`;
  two such vertices contradict h27). The `.vertex` entry occurs exactly for the closed-loop family
  (`L`/`R`, `V` and three lines off the target), which needs its own `G = 0` argument.

**Progress (agent-p2j-partner, 2026-12-12), [R.15a.3.p2j] step (1).** File
`Assembly/PartnerIdentityRouting.lean`, [R.15a.3.p2j.h4]–[h17], standard tactics only (the first
version's kernel-only command was removed on the lead's decision: no custom metaprogramming).
- Route: no routing is computed. The routing exists by [GE.7q] (`canonicalRouting_isSome`) and
  [h5]. For *every* routing of a handbag, conservation at each 2-valent vertex plus antisymmetry
  gives each half-edge the loop coefficient `±c` (`c` = that of target half-edge `0`), and `c ≠ 0`
  because the coordinate half-edge has coefficient `1` ([h6], [h10]–[h13]). So there is no hard
  direction and the target rows have rank `1` ([h7]): `hardShape = .tree`. No on-shell insertion:
  `ctCurrent` has no uncut line off the target; for `ctQuark` the uncut line off the target meets
  the cut line at a photon vertex, whose `q` source (`±1`) tells the two apart ([h14]–[h17]).
  The free flavor `f` never enters (simp evaluates the `![…]` tables), so no flavor transport
  was needed (the lead's route (a) suggestion; [N.V.eq] not used).
- [h9] `evalD_disExpr_of_tree`: for such a graph, `evalD D (disExpr …) ε = ctCoeff t ε ·
  couplingFactor · limUnder η (∫ termEvalDAt t false 0 0 ℓ η ε ∂pinMeasure)`, `t` the base term
  with `uvSubsOf R`. This is the entry point of steps (2)–(3).
- Still open: steps (2)–(5) of the list above. Step (2) needs `preIntegrandD` of the four base terms
  unfolded through `openChain` [GE.E24] (pattern: [GE.15.pex3] in `PairChainNestExamples.lean`,
  `simp (config := {decide := true}) [openChain, Term.base, walkQuark, …]` with `f` free) and the
  `ctQuark` flat line [GE.E24i] reduced with [R.15a.3.p1]; then `ctCoeff`: `δ₂` vs `δ₁` ([GE.15l]).
  [R.15a.3.p2h], [R.15a.3.p2i]: not started in this branch.

**Progress (agent-p2j-step2, 2026-12-12), [R.15a.3.p2j] step (2), left side, chain level.** File
`Assembly/PartnerIdentityChain.lean`, [R.15a.3.p2j.h18]–[h27], standard tactics only.
- At regulated direction `0` every `l̸_T` atom has coefficient `0`; [h18]–[h21] run the pipeline
  [GE.E24g] on the explicit flat lines (with their zero `l̸_T` terms) by `simp`.
- [h23]/[h24] `openChain` of the left handbags (`[0, 2, 4]`, `[0, 6, 2, 4]`); [h25]
  `chainMatTD_ctCurrentLeft = Q_f² • photonChainMat` ([h22]: `(2 − d) v̸` / `P̸ v̸ P̸`, `v` the cut
  momentum); [h26] `chainMatTD_ctQuarkLeft = (−Q_f² k²/(k² + iη)) • photonChainMat` (`k` = momentum of
  half-edge `6`, `k̸ k̸ = k²`); [h27] the ratio `−k²/(k² + iη)` when the cut momenta agree.
- Still open for step (2): (a) the right side: `ctQuarkRight`'s chain `[0, 2, 4, 6]` has the vertex
  `−i k̸₆` on the target leg `6` and the propagator on line `4`, so it needs `propMom 6 = propMom 4`
  (conservation at the 2-valent `ctQuark` vertex) before `k̸ k̸ = k²`; same `simp` pattern otherwise;
  (b) lifting [h27] to `preIntegrandD` / `termEvalDAt`: the two graphs have different `Assign` types
  (8 vs 6 half-edges), so the `σ` sums (colour deltas, target spins) need a reduction to the target
  legs (precedent `sum_pdfTree_quark`, [GE.E33w]); and the routings are abstract (h14–h17), so the
  cut momentum, target-leg momenta and `cutJac` of the two graphs must be compared as functions of `ℓ`
  (both loops have coefficient `±1` on every half-edge, [h10]–[h13]; possibly a change of variables
  `ℓ ↦ −ℓ − c q`). `ctCoeff`: `δ₂` vs `δ₁`, [GE.15l]. Steps (3)–(5) not started.

**Progress (agent-p2j-step2b, 2026-12-12), [R.15a.3.p2j] step (2), both sides, pre-integrand
level.** Files `Assembly/PartnerIdentityChain.lean` [h28]–[h35], `Assembly/PartnerIdentityLift.lean`
[h36]–[h54], standard tactics only (`grind` for the colour equalities).
- (a) done: right side. [h30] conservation at the `ctQuark` vertex gives `propMom 6 = propMom 4`;
  [h34] `chainMatTD_ctQuarkRight = (−Q_f² k²/(k² − iη)) • photonChainMat` (`feynmanDenom false`,
  `k` = momentum of half-edge `4`); [h35] the ratio.
- (b) done: [h39]–[h42] colour factors (`δ`s of lines and vertices, as `if … then 1 else 0` on
  `colAt`); [h43]–[h46] the index sum (for an assignment-independent matrix `N`) is
  `∑_{c, s0, s1} handbagAmp · N s1 s0` (target amplitude at the two target-leg momenta); [h48]–[h51]
  `preIntegrandD` of the four base terms in closed form; [h53]/[h54]
  `preIntegrandD(ctQuark) = (3!·6!)/(4!·8!) · (−selfRatio) · preIntegrandD(ctCurrent)` when the
  target-leg momenta (`vertexMom 0`, `vertexMom 1`) and the cut momentum (`propMom 2`) agree.
- (c) open: matching momenta as functions of `ℓ`. The routings are abstract; each half-edge has
  loop coefficient `±c` with `c = ±1`, but the `q` coefficients are routing-dependent (the
  coordinate line may carry `q`). Needed: an affine, measure-preserving map `ℓ ↦ s ℓ + a q` of
  `LoopMomenta` (light-front components) between the two graphs with `vertexMom 0/1` and
  `propMom 2` matched, compatible with `cutJac`, `FreeLoop`/`hardMap` at `dir = 0` and `pinMeasure`
  in [GE.E29]; then `termEvalDAt(ctQuark) = (label ratio) · (−selfRatio) · termEvalDAt(ctCurrent)`
  pointwise and the integrals by change of variables. Alternative: fix the routings to
  `Canon.canonicalRouting` (via [GE.7q], `routing` is canonical) and compute their coefficients by
  `decide`, which makes the matching explicit.
- (d) open: `ctCoeff` `δ₂` vs `δ₁` ([GE.15l], [H2.w]). Steps (3)–(5) not started.

**Progress (agent-r15c1-bridge, 2026-12-12), issue #80.** New file `Graphs/LowOrderUV.lean`.
- Proved for every routing `R` (not only the canonical one), from `cons_loop`, the signatures [G.7]
  and connectedness: [R.15c.1.h32] a `.selfEnergy` entry forces two vertices carrying `g_s`;
  [R.15c.1.h37] no `.vertex` entry when `gPower ≤ 1` (the loop's 3 uncut lines off the target end
  only on the photon vertex `C` of one line and on the one `g_s` vertex `N`, which have `2 + 3 < 6`
  legs; the other photon vertex is across the cut); [R.15c.1.h38] `uvSubsOf R = []` at `k ≤ 1`
  (in `DimRegLowOrder.lean`). So the earlier note "the `.vertex` entry occurs for the closed-loop
  family" is wrong: a 3-line closed quark loop through both currents is always cut.
- [R.15c.1.h39] `hardShape_eq_tree_of_ker`: `hardShape R = .tree` once every `c : loops → ℚ`
  annihilated by all target half-edges is `0` (no candidate direction, full target rank).
- **Next: the kernel condition.** For such `c`, `f h := ∑ₖ loopCoeff h k · c k` is a circulation
  (`pair_loop`, `cons_loop`) vanishing on target half-edges; `c j = f (coord j)`. Show `f = 0` at
  `k ≤ 1` by the support argument of h32/h37 (support vertices: the photon vertices `L`, `R` with
  2 legs, the one `g_s` vertex `V` with ≤ 3 legs; cut lines now allowed). Cases: `L–R` double line
  (isolated pair, `connected`); triangle `L–R–V` or tadpole at `V` (the target then has one leg
  or `V` cannot reach a photon vertex: `target_cut`, `photon_reach`); `L–V` (or `R–V`) double
  line: **the closed-quark-loop family** — two quark lines `L⇉V`, `V`'s gluon to the target, `R`
  joined to the target only. It is a DIS graph at `k = 1`, has no `uvSub` entry, and its bubble
  direction annihilates the target, so `hardShape ≠ .tree`: it needs the separate `G = 0`
  argument (4-d colour trace `Tr tᵃ = 0`; `d`-side value of `.one`/`.other`).
- Still open after that: (a)–(d) of h22 per shape (the [GE.E26]/[GE.E13] bridge), the family.

**Progress (agent-r15c1-tree, 2026-12-12), issue #80.** New file `Graphs/LowOrderTree.lean`.
- Proved [R.15c.1.h45] `circulation_eq_zero_lowOrder`: at `gPower ≤ 1`, a `pair`-antisymmetric,
  conserved half-edge function vanishing on the target legs is `0` unless the graph is a
  [R.15c.1.h44] `PhotonBubble` (a photon vertex with both lines to one **non-target** vertex; the
  cat's-ears chain `T → L → T` is not a bubble). Cases: `P–P'` double line or self-line at `P`
  (connectedness), triangle `P–N–P'` (target left with one leg: `target_cut`), tadpole at `N`
  (`photon_reach`, or an odd number of quark-like legs at `N`: [R.15c.1.h40] parity).
- Hence [R.15c.1.h46] trivial kernel of the target rows and [R.15c.1.h47]/[R.15c.1.h48]
  `hardShape R = .tree` for every routing of a non-bubble `k ≤ 1` DIS graph.
- [R.15c.1.h49] `photonBubble_shape`: in a bubble, `N` carries `g_s` and has a third leg `e` on the
  target (the closed-quark-loop family; `N` is `qqg`, `e` the gluon — field not yet stated).
- [R.15c.1] now has in context `uvSubsOf R = []` and `PhotonBubble ∨ hardShape R = .tree`; the one
  `sorry` remains. **Open:** (i) bubble: the 4-d value is `0` by `Tr tᵃ = 0` — needs a lemma
  splitting the `σ`-sum of [GE.E13]/[GE.E26] over the loop's quark colours (`colorFactorD` is the
  only factor depending on them) — and the `d`-value is `0` because `openChain`/[GE.E24n] miss `N`
  (needs the chain functions evaluated on an arbitrary labelling); (ii) (a)–(d) of h22 on the tree
  shapes, the [GE.E26]/[GE.E13] bridge at `d = 4`. Both are multi-lemma tasks; not started.

**Progress (agent-r15c1-bubble, 2026-12-12), issue #80.** New file `Graphs/LowOrderBubble.lean`.
- `d`-side of the bubble done for an arbitrary labelling: [R.15c.1.h50] `photonBubble_legs` (`P` has
  legs `{a, b}`, `N` has `{pair a, pair b, e}`, `e` not quark-like); [R.15c.1.h53] quark walks from
  outside a vertex set closed under "line ends in it ⇒ starts in it" never enter it; hence
  `openChain`, `openChains`, `pairChain` are `none` (h54–h56) and [GE.E26] is `0` (h57, h61).
- Zero regulated integrals: [R.15c.1.h58] `splitDR r 0 = 0` everywhere (normal forms + [P0.U1]),
  [R.15c.1.h59] `endpointRegAny 0 = 0`; so [R.15c.1.h60] `termEvalDBare radialDimReg t = 0` for every
  hard shape (incl. `.one`) once [GE.E26] vanishes. [R.15c.1.h62] `termEvalD = 0` for bubble terms.
- [R.15c.1.h63] closes the bubble branch given `termEval u = 0`; [R.15c.1.h64] reduces that to
  `∀ L η, preIntegrand u L η = 0`. The one `sorry` of [R.15c.1] is now the conjunction
  `(PhotonBubble → ∀ L η, preIntegrand u L η = 0) ∧ (hardShape R = .tree → per-term claim)`.
- **Open (i), 4-d colour trace.** [GE.E13]'s body mixes spin and colour inside `vertexFactor` and
  `lineFactor`; there is no factorization lemma (`colorFactorD_eq_prod` is for [GE.E25] only). Plan:
  (1) fields: `a, b` are quark/antiquark (photon legs quark-like, h50), so their colour type is
  `Fin 3`; (2) congruence: every factor of the body except `vertexFactor N` reads the colours at
  `a, b, pair a, pair b` only through the `δ`s of `P` (`current` colour rule) and of the two lines;
  (3) split `∑ σ` by the map "set the four loop colours to `0`": on each fibre the `δ`s force one
  colour `i`, and `vertexFactor N` contributes `(tᶜ)ᵢᵢ` times an `i`-independent factor;
  `gellMann_trace` (`Foundations/ColorSU3.lean`) gives `0`. Expect a 200–400 line file.
- **Open (ii)** unchanged: (a)–(d) of h22 on tree shapes.

**Progress (agent-r15c1-trace, 2026-12-12), issue #80.** New files `Graphs/LowOrderBubbleColor.lean`,
`Assembly/BubblePairs.lean`. Open (i) of agent-r15c1-bubble is **done**: the bubble conjunct of the
`sorry` in [R.15c.1] is proved; the `sorry` is now only the tree-shape conjunct (open (ii)).
- Route (differs from the fibre plan above): a colour shift `s` ([R.15c.1.h65]–h66) rotates
  `c ↦ c + 1` the fundamental labels of the half-edges at `P` and `N` (`s³ = id`, h79). Every factor
  of [GE.E13] except `vertexFactor N` is `s`-invariant: vertices away from `P`, `N` (h69, locality),
  the photon vertex (h72, colour `δ`), lines and pair projections (h67, `δ` per line), the target
  (h68). Then `body σ + body (sσ) + body (s²σ) = 0`: if the labels at `pair a`, `pair b` differ,
  the `δ`s at `P` (h73) and on the loop lines / quark pair projections (h76–h78) make all three `0`;
  otherwise the `qqg` factor sums to `(spin) · Tr tᵃ = 0` (h74, h75, `su3.traceless`). Summing
  over the bijection `s` gives `3 ∑σ body = 0` (h80); graph-level form h82 (`N` is `qqg`, h81).
- Hypothesis of h82 on the term: gluon pair projections sit on non-quark lines (else a loop line
  could lose its colour `δ`). It holds for every remainder term: [RG.11.d8] adds gluon pairs only on
  gluon attachments (h83), kept through the subtraction recursion (h84, as [R.15c.1.h21]).
- **Open (ii)** unchanged: (a)–(d) of [R.15c.1.h22] on tree shapes.

**Progress (agent-p2j-momenta, 2026-12-13), [R.15a.3.p2j] step (2) (c), (d), step (3) helpers.** File
`Assembly/PartnerIdentityMomenta.lean`, [R.15a.3.p2j.h55]–[h85], standard tactics only.
- (c) done, **route: affine change of variables between the abstract routings** (no canonical
  routing computed). [h55]–[h59]: one loop, one cut line `c` (half-edge `2`, [h71]) — the solve loop
  is the only loop, the cut line is on shell at the light-front part `p` of its momentum ([h59]);
  [h63] `termEvalDAt` of the base term is `(2π)^{−4} · cutFactor(p⁺) · preIntegrandD` at the solved
  momenta (free-loop integral over a point, `|det| = 1`). [h73]–[h76] conservation: target legs carry
  `p − q` (`legMom`, [h77]) and `−(p − q)`; the `ctQuark` line `6` / `4` carries `p − q` ([h68]).
  [h78]/[h79] pointwise identity when the two `lfMom` agree; [h69] `ℓ ↦ ±ℓ + w` preserves Lebesgue
  measure on one-point loop spaces; [h80]/[h81] the identity under `∫ ∂pinMeasure` at fixed `η`:
  `∫ val(ctQuark) = (3!6!)/(4!8!) · ∫ −k²/(k² ± iη) · val(ctCurrent)`, `k = legMom`.
- (d) done: [h82] `ctCoeff` is `δ₁` / `δ₂` ([GE.15l]); [h83] equal under [H2.w].
- Step (3) helpers: [h84] `η`-independence of `termEvalDAt` from that of `preIntegrandD` (the
  `ctCurrent` pre-integrands h48/h49 have no `η`); [h85] [R.15a.3.p2g] with `±iη` (needed for the
  right side, `feynmanDenom false`).
- **Next.** (i) The limit lemma per side (drafted, not committed: whnf timeout in the final
  `congr`; combine h80/h81, h84, h85 with `s = ±1`, `i0Sign`). Its hypotheses: integrability of
  `ℓ' ↦ termEvalDAt(ctCurrent) ℓ' 0 ε` (from [H3] `hT`, the real step 3), measurability of
  `ℓ' ↦ k²` and `k² ≠ 0` a.e. (`k² = −2p·q + q²` with `p` on shell: a nonconstant function of
  `(p⁺, p_T)`, zero set null). (ii) Assembly into [R.15a.3.p2j]'s first two conjuncts:
  [h9] `evalD_disExpr_of_tree` (`uvSubsOf R = []` since every line meets the loop and line `2` is
  cut), `card × label = 1` ([h3]), h82/h83, `couplingFactor` exponent `0` both. (iii) Steps 4–5
  unchanged.

**Progress (agent-p2j-limit, 2026-12-13), [R.15a.3.p2j] step (3), first two conjuncts.** File
`Assembly/PartnerIdentityLimit.lean`, [R.15a.3.p2j.h86]–[h104], standard tactics only.
- Per-side limit (no whnf timeout): abstract lemma [h87] (`c ∫ −selfRatio(V)·F → −c ∫ F` for
  `η`-independent integrable `F`, from [h85] via `Tendsto.congr'`), specialised in [h90]/[h91]
  with [h80]/[h81] and the `η`-independence [h88]/[h89] of the `ctCurrent` value.
- `k²` measurable ([h96]/[h97]) and `≠ 0` a.e. ([h100]): Fubini over `(ℓ⁺, ℓ_T)` ([h98]); on a
  line of fixed `ℓ_T`, `p⁺k² = −2q⁻p⁺² + 2q⁺q⁻p⁺ − q⁺p_T²` is a nonzero quadratic ([h99],
  `q_T = 0`, `q⁻ ≠ 0` [h103] for `x > 0`, `Q ≠ 0`); the null set is lifted by `pi_eval_preimage_null`.
- Assembly ([h94]/[h95], [h101]/[h102]): [h9], `uvSubsOf R = []` ([h92], the loop meets the
  target), `card = nV!·nH!` ([h2]), `δ₁ = δ₂`, equal coupling exponents; [h104] the eventual form.
- [R.15a.3.p2j] proof now reduces to one bundled `sorry` (`hI` in `Factorize.lean`): the
  integrability of `ℓ' ↦ termEvalDAt(ctCurrent) ℓ' 0 ε` (both sides, large `Q`, `ε` near `0`)
  and conjuncts 3–4 (region terms, step 4).
- **Next.** (i) Integrability from [H3] `hT.decay`/`leg_support`: write the `ctCurrent` value as
  `(2π)^{−4} cutFactor(p⁺) ·` [h48] (`termEvalDAt_base_of_oneCut`); the target amplitude at
  `k = p − q` decays in `k²`, `k_T`; `|k⁺|^{η−1}` integrable, `k⁺` bounded by `leg_support`;
  `p⁻ = p_T²/(2p⁺)` grows at `p⁺ → 0` but `k² ~ −q⁺p_T²/p⁺` there, so the decay controls it.
  (ii) Steps 4–5 unchanged.

**Progress (agent-p2j-integrable, 2026-12-13), [R.15a.3.p2j] step (3) (i), integrability.** File
`Assembly/PartnerIdentityIntegrable.lean`, [R.15a.3.p2j.h105]–[h125], standard tactics only.
- [h110] `ctCurrentVal k f d p = cutFactor(p⁺) Σₓ handbagAmp(k, f, p−q, p−q)ₓ · (Q_f² handbagMat(d, p̂))ₓ`;
  [h122]/[h123] the `ctCurrent` value [GE.E29] is a constant times it at `p = ±ℓ + c q` ([h63], [h48],
  [h68], [h67]); [h121] affine change of variables for integrability.
- [h119] `Integrable (ctCurrentVal k f d)` for `q⁺ < 0`, `q_T = 0`: zero off `U = {0 < p⁺ < P⁺ + q⁺}` up
  to the null hyperplane `p⁺ = P⁺ + q⁺` ([H3] `leg_support`, [h117]); continuous on `U` ([H3]
  `holder` with decay power `0`, [h107], [h113], [h118]); on `U` dominated by `K · lfDom` ([h105],
  [h106]: `s⁻¹(1 + ‖v‖²/s)⁻²`, integrable by the scaling `v = √s w` and Fubini) using [H3] `decay`
  at power `3/2` ([h114]), `k² = (−q⁺)u − 2k⁺q⁻` ([h116], `u = ‖p_T‖²/p⁺`) and the real bound [h108]
  `1 + u ≤ G·(1 + |k²|/m²)`. Born-matrix entries are continuous linear in `cvec p̂` ([h111], [h109]).
- [h125] the integrability input of [h104] for every `Q`, `ε` (`x > 0`, [h124] `q⁺ < 0`). In
  `Factorize.lean` the TODO `sorry` of [R.15a.3.p2j] now covers only conjuncts 3–4 (`h34`).
- **Next (step 4).** No region infrastructure for the handbags exists yet: classify `Region` of
  `ctCurrentLeft/Right` and `ctQuarkLeft/Right` (`{A // IsRegion A}`), their order, unfold
  `subtractionTerm` / `approxTerm`, then the values ([GE.E26b]/[GE.E26c]/[GE.E26e]) and the
  `η → 0` limit (same pattern as [h80]–[h91]; integrability now available from [h119]).

**Progress (agent-p2j-regions, 2026-12-13), [R.15a.3.p2j] step 4, region structure.** File
`Assembly/PartnerIdentityRegions.lean`, [R.15a.3.p2j.h126]–[h152], standard tactics only.
- Regions: [h126]–[h131] `IsRegion` of `{0}` (all four handbags) and `{0, 3}` (`ctQuark`);
  [h132]–[h135] these are all (target in `A`, photon vertices not). Order: `{0, 3} < {0}` [RG.8].
- Subtraction sums: [h136]/[h137] abstract one- and two-element posets; [h138]–[h141]
  `∑_R evalD(C_R Γ) = evalD(T_{0}Γ)` (`ctCurrent`) and `evalD(T_{03}Γ) + evalD(T_{0}Γ) −
  evalD(T_{0}T_{03}Γ)` (`ctQuark`), `T_A = linearCombination (approxTerm A)`.
- [h143]–[h146] `approxTerm {0}` is the single term with `.quark 0 1` (all four handbags).
- Nested term `0` ([h151]/[h152]): `T_{0}T_{03}Γ` has projections at chain positions `(0,3)`,
  `(1,3)` (left) / `(0,3)`, `(0,2)` (right), not strictly nested, so no chain [GE.E24u] and
  pre-integrand `0` ([h147]–[h150]: `pairCuts` of two unnested projections, `pairChain = none`,
  `preIntegrandD = 0` via `preIntegrandD_eq_PPD` (RegionMatPoly h120), tree value `0`).
- `Factorize.lean`: the TODO `sorry` of [R.15a.3.p2j] now covers only the values (`hR`):
  `card·evalD(T_{0}Γ_cur) + card·(evalD(T_{03}Γ_q) + evalD(T_{0}Γ_q)) = 0`, both sides.
- **Next.** (1) `evalD(T_{0}Γ_q) = 0`: the term is in [GE.E26d] (`pairOnTargets [0,6,2,4]
  [.quark 0 1]`); its hard matrix `pairHardMatD` contains `V(ctQuark) L(6)` at the projected
  momentum `k̂` (`momProj {0}`), `k̸̂ k̸̂ = k̂² = 0`; run the [GE.E24g] pipeline as in h18–h26.
  (2) `evalD(T_{0}Γ_cur)` and `evalD(T_{03}Γ_q)` via [GE.E26d] / [GE.E26e] (pieces [GE.E24z2]:
  outer `L(4) γ⁺/2 L(6) V(ctQ) L(0)` gives `−δ₂ k²/(k² ± iη)` times the same hard trace), then
  the `η` limit as h87/h90 (needs integrability of the projected-Born integrand, a variant of
  h119 with the hard part at `k̂`; check `momProj`/`onShellHard` on `hardMap`, `cutJac` first).
  (3) Step 5 (antiquark orientation), [R.15a.3.p2h], [R.15a.3.p2i] unchanged.

**Progress (agent-p2j-regionvals, 2026-12-13), [R.15a.3.p2j] step 4, values.** File
`Assembly/PartnerIdentityValues.lean`, [R.15a.3.p2j.h153]–[h158], standard tactics only.
- Left side, done: `evalD(T_{0}Γ_q) = 0` ([h158]). [h153] the hard matrix [GE.E24x] of the chain
  `[0, 6, 2, 4]` at `dir = 0` is `c (2 − d) γv γw γw` (resp. `P̸v̸P̸w̸w̸`) by [h20]/[h21], `w` the
  momentum of line `6` (`ctQuark → photon`); [h154] after `momProj {0}` that line carries
  `±(ℓ⁺, 0, 0_T)` (`qCoeff 6 = 0` by Q-I6 [GE.7u], [h157]), so `w̸w̸ = w² = 0`; [h155] the
  pre-integrand [GE.E26d] is `0`; [h156] a tree term with pre-integrand `0` at `dir = 0`, `lsq = 0`
  has value `0`. In `Factorize.lean` the TODO `sorry` no longer contains this term (`hR'`).
- **Right side, blocked (decision needed): `T_{0}Γ_q` of [R.15a.3.c4] is not `0` and its `η → 0`
  limit is expected to diverge.** Chain `[0, 2, 4, 6]`; the hard line is
  `V(vtx 6) L(4) V(vtx 4) L(2) V(vtx 2)`, with `V(vtx 6)` the `ctQuark` vertex. [GE.E23a]
  `ctVertexLineD` slashes `t.propMom ho` of the **outgoing** half-edge `ho = 6`, i.e. the line
  `ctQuark → target` (an `A`–`H` line, kept exact by [RG.11.d5] `momProj`), while `L(4)` is at the
  projected `k̂ = (k̂⁺, 0, 0_T)` with `k̂² = 0`, so its denominator is `∓iη`. The hard trace is
  `tr(k̸ k̸̂ (2−d) v̸̂ k̸̂ …)/(∓iη) ∝ k⁻ q⁻/η ≠ 0` (`k⁻` the exact target-leg minus component the blob
  sees). On the left side the same vertex reads line `6` (`ctQuark → photon`, projected), hence `0`.
  The vertex factor of a vertex outside `A` should see the projected momentum (its `vsub` is
  projected; `Term.vertexMom` gives that), so the asymmetry comes from [GE.E23a] reading `lsub`
  of the outgoing line, not `vsub`. Base terms are unchanged by either choice (`vsub = lsub = id`).
  Options: (a) [GE.E23a] `ctQuark` uses `t.vertexMom ho` (vertex substitution) in place of
  `t.propMom ho` — both handbags' `T_{0}Γ_q` then vanish as in [h153]–[h158] (recommended);
  (b) keep [GE.E23a] and restate the right partner identity (no physics reason found).
  Approved definition: needs the project lead. The right conjunct of `hR'` stays in the `sorry`.
- **Next.** (1) Decision on the right side. (2) Left side: `T_{0}Γ_cur` [GE.E26d] and
  `T_{03}Γ_q` [GE.E26e] (outer piece `L(4) γ⁺/2 L(6) V(ctQ) L(0)`, all exact, `−δ₂k²/(k² ± iη)`),
  integrability of the projected Born integrand (variant of [h119]; `hardMap` with `hardPlus`,
  `cutJac` without the hard cut line), `η` limit as [h87]/[h90].

**Progress (agent-r15c1-limits, 2026-12-12), issue #80.** New files `Assembly/DimRegTreeLimit.lean`,
`Graphs/ElimPoly.lean`, `Graphs/FlatMatPoly.lean`. The `sorry` of [R.15c.1] is unchanged (tree
conjunct); these are reductions toward (a)–(d) of [R.15c.1.h22].
- Decided by agent: route through a **finite `ε`-decomposition** of [GE.E29],
  `termEvalDAt u false 0 0 ℓ η ε = ∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)` (`cⱼ` continuous at `0`, `Fⱼ` free of `ε`).
  [R.15c.1.h86] turns it into (a)–(d) of h14 (bound `∑ (‖cⱼ(0)‖+1) Bⱼ`, `G ℓ ε = ∑ cⱼ(ε) F0ⱼ ℓ`);
  [R.15c.1.h87] gives the per-term statement from it plus the bridge: (d) comes for free, since
  the bridge at `ε = 0` identifies `lim_η termEvalAt` with `∑ cⱼ(0) F0ⱼ`.
- [R.15c.1.h85]: the bridge for the integrated value follows from the integrand-level bridge
  `preIntegrandD u ⟨0, L, 0, true⟩ η 4 = preIntegrand u L η` ([GE.E26] at `d = 4` vs [GE.E13]).
  [R.15c.1.h88]: the decomposition of [GE.E29] from one of [GE.E26] (pieces integrable in `m`).
- Where `d` enters [GE.E26] at `dir = 0`, `lsq = 0`, `r = 2`: [GE.E23b] `photonSplit` (rational,
  poles at `d = 2`) and [GE.E24g] `flatMatD`. Proved: [R.15c.1.h92] pair elimination `elimN` is
  polynomial in `d` (`elimNP`, degree ≤ input + steps; atoms free of `d`, h94/h95); [R.15c.1.h97]
  success of [N.E2] is `d`-independent and its degree-0 part is the elimination of the `l̸_ε`-free
  terms; [R.15c.1.h98] `flatMatD H d ts = ∑ₛ Pₛ(d) γ(v₁)⋯γ(vₖ)` (`Pₛ` polynomial, `deg ≤` a term
  length of `ts`, products free of `d`).
- **Next:** (1) lift h98 through `chainMatTD` (the `.sections.flatMap` of [GE.E24l] is a list of
  flat terms free of `d`) and `preIntegrandD` to a decomposition `cⱼ(ε) = (4−2ε)^p · ab_s(4−2ε)`,
  needing a degree bound uniform in `(L, η)` (word lengths depend only on the graph); (2) the
  integrand bridge at `d = 4` (`elimN_four` [N.U10] gives the pipeline side; the chain layer vs
  [GE.E13] index sum remains, per labelling); (3) bounds and `η`-limits of the pieces (H3 `decay`;
  `holder`/Plemelj for the uncut `k = 1` propagator; no Plemelj lemma in the project yet).

**Progress (agent-r15c1-split, 2026-12-13), issue #80.** New files `Graphs/ChainMatPoly.lean`,
`Assembly/DimRegTreeSplit.lean`. The `sorry` of [R.15c.1] is unchanged (tree conjunct).
- Done, next (1) of agent-r15c1-limits for **single-chain** DIS terms (`pdf = none`,
  `openChain u = some hs`): word lengths of the flat lines of [GE.E24l] are `≤ 18 |hs|` for every
  `(L, η, pm, μT)` (h99–h106: `matLine ≤ 4`, `momLine ≤ 1`, quark line `≤ 9`, vertex and
  counterterm lines `≤ 1`, chain `≤ 2|hs|` factors), so with h98 `chainMatTD = ∑_{k ≤ 18|hs|} d^k Aₖ`
  (h107, h108; `Aₖ = chainCoeff`, a choice, h111). Then (h113) `preIntegrandD u ⟨0,L,0,true⟩ η
  (4−2ε) = ∑_{(b,k)} splitCoeff u (b,k) ε · splitPiece u hs (b,k) L η` with
  `splitCoeff = (4−2ε)^k · (−a_i | b_i)(4−2ε)` of [GE.E23b], continuous at `ε = 0` (h110).
- h115/h116: with h88 and h87, the per-term statement for a single-chain tree remainder term
  follows from the `d = 4` bridge `hb`, integrability of each `splitPiece` in `m`, and
  measurability / domination / a.e. `η`-limit of each integrated piece `splitTerm` (h114).
- Remark for (3): the pieces are coefficients of a polynomial in `d` of degree `≤ N`, so each is a
  fixed linear combination (inverse Vandermonde) of the chain matrix at `N + 1` values of `d`;
  bounds / limits of `splitTerm` can be taken from those of [GE.E26] at fixed `d`.
- **Open:** (i) the pair-projected remainder terms (region terms `C_R Γ`) go through
  `preIntegrandMCD` / `preIntegrandPPD` ([GE.E26b], [GE.E26c]); the same split works (products of
  chain matrices, degrees add) but is not written. (ii) the bridge `hb` at `d = 4` (chain layer vs
  the 4-d index sum of [GE.E13]; `elimN_four` covers the pipeline). (iii) bounds and `η`-limits of
  the pieces (H3 `decay`; Plemelj-type estimate for the uncut `k = 1` propagator).

**Progress (agent-r15c1-region, 2026-12-13), issue #80.** New files `Graphs/RegionMatPoly.lean`,
`Assembly/DimRegRegionSplit.lean`. The `sorry` of [R.15c.1] is unchanged (tree conjunct).
- Done, open (i) of agent-r15c1-split (**pair-projected region terms**, `pairProj ≠ []`,
  `pdf = none`). Decided by agent: a generic route instead of copying the `chainCoeff` choice.
  [h117] `PolyLE N f` (polynomial of degree `≤ N` in `d`), closed under `+`, `·` (degrees add),
  finite / list sums and products, `d`-independent `if`. [h118] `interpCoeff`: the coefficients
  are Lagrange-interpolation combinations of the values at `d = 0, …, N` (no choice, so
  measurability / bounds transfer from fixed `d`). [h119] any pre-integrand `−a F_g + b F_PP` with
  `F_pm` in `PolyLE N` is a finite `ε`-split with the coefficients `splitCoeff` [h109].
  [h120] photon-mode parts `ppModeD` of [GE.E26c] (`ppTModeD` for [GE.E26d], `ppNModeD` /
  `ppNestAmpD` for [GE.E26e]); `preIntegrandD = preIntegrandPPD = −a ppMode_g + b ppMode_PP` for
  `pairProj ≠ []` (`openChain`, `openChains` are `none` there). [h121]–[h125] degree bound
  `ppDeg t = (36|hs| + 2)(|cs| + 2)`, uniform in `(L, η)` (pieces [GE.E24z2] have words
  `≤ 36|hs| + 2`, at most `|cs| + 2` pieces, [GE.E24z4] is a product of their reductions).
  [h126] `preIntegrandD_eq_split_region`. [h127]–[h129] the analogue of h114–h116:
  `tendsto_term_of_remainder_tree_region` (per-term statement of [h15] for a pair-projected tree
  remainder term from the bridge `hb`, integrability of `regionPiece`, and measurability /
  domination / a.e. `η`-limit of `regionTerm`).
- Toward (iii): [h132] `regionPiece_eq_sum` (rfl) and [h133] `regionTerm_eq_sum`: each integrated
  piece is a fixed combination `∑_{i ≤ ppDeg} w_{i,k} · regionModeTerm pm i`, the integrated
  photon-mode part at the fixed dimension `d = i`. So (iii) reduces to bounds / limits of
  [GE.E26c]'s mode parts at finitely many fixed integer `d` (no `ε` left).
- **Plan for (ii), the `d = 4` bridge** `preIntegrandD u ⟨0,L,0,true⟩ η 4 = preIntegrand u L η`
  (per labelling; tree DIS terms, `hasCt = false`). Layers, outermost first:
  (b1) photon layer — **done**: [h130] `photonWeight d = a(−g) + b P P` for all `d`; [h131]
  `∑_{ρL,ρR} w X = a ∑_ρ (−η_ρ) X_ρρ + b ∑ P_ρL P_ρR X` (the `−g` / `P P` modes of [GE.E26]).
  (b2) assignment split: `Assign Γ ≃ colour × spin` per half-edge; `∑_σ` of [GE.E13] =
  `∑_{σ tgtSpinOnly}` × sum over the internal labels; the colour parts of `vertexFactor` /
  `lineFactor` sum to `colorFactorD` (to check against [GE.E25]'s definition first).
  (b3) Dirac layer: along the chain `hs`, `∑` over internal Dirac labels of the products of the
  vertex and line Dirac entries is the entry `[a₀, b₀]` of the matrix product (induction on `hs`,
  `Matrix.mul_apply`); the target lines give `targetFactor`.
  (b4) Lorentz layer: the gluon propagators and the photon slot, contracted with `η`, are the
  `idx` atoms of the flat line [GE.E24d]; at `d = 4` `elimN_four` [N.U10] and `contract_four`
  identify `flatMatD H 4 ts` with the 4-d contraction (needs: the `flatMat4` of the flat line
  equals the 4-d matrix product with explicit index sums — the "chain layer vs [GE.E13]" step).
  (b5) region terms: [GE.E26d] / [GE.E26e] use the Fierz form of [GE.E10c]; the bridge needs
  `pairFactor` of [GE.E13] = `∑_{u,v} M[u,v] · pairSpinFactor` (4-d Fierz, per projection) and,
  for nested projections, the `tr(M γ⁻/2) · ∏ tr · M_outer` factorization.
  Risk: (b4)/(b5) are per-labelling statements about `find?`-chosen chains; a mismatch for some
  labelling would make `hb` false for that term (then record as a blocker, not weaken).

**Progress (agent-r15c1-bridge4, 2026-12-13), issue #80.** New files `Graphs/BridgeColor.lean`,
`Graphs/BridgeCutSign.lean`. The `sorry` of [R.15c.1] is unchanged.
- (b2) done for single-chain DIS terms. [h134]–[h136] `tgtProj` (spin labels off the target set to
  `0`; `colorFactorD` and `targetFactor` read only what it keeps). [h137]/[h141] every vertex factor
  without a bosonic rule is `vertexDirac × vertexColor` (`vertexColor` = the vertex part of
  [GE.E25]); [h138]/[h139] `colorFactorD = ∏ vertexColor · ∏ lineColor`, `lineFactor · lineColor =
  lineFactor`. [h142] `preIntegrand_eq_colorSplit`: [GE.E13] = label·`1/4π`·sign·`∑_{σ tgtSpinOnly}
  colorFactorD σ · targetFactor σ · diracSum σ` (no pair projections, no `ggg`/`gggg`/ghost
  vertex), `diracSum` = photon-weighted sum of `∏ vertexDirac · ∏ lineFactor` over the fibre of σ.
  [h143] `preIntegrandD_four_eq_of_dirac`: for `openChain t = some hs` the bridge `hb` of [h116]
  follows from the per-assignment Dirac identity `diracSum σ = M_σ[row, col]` (only at σ with
  `colorFactorD σ ≠ 0`) — layers (b3)–(b4).
- **Blocker found (stopped on the bridge, per the task's rule): `hb` is false for chains whose
  fermion flow crosses the cut from right to left (antiquark targets).** [GE.E10a] `quarkLineMat`
  slashes `propMom ho` on a cut quark line (`ho` the outgoing-quark half-edge); [GE.E22]
  `quarkLineD` slashes the positive-energy momentum of the left half-edge (B49 decision,
  2026-12-08, which changed [GE.E22] only). They differ by a sign when `vtx ho` is right of the cut.
  Concrete example, proved as [h144] `antiHandbag_cut_slash`: the order-zero antiquark handbag
  ([H.B1]; `openChain = [1, 5, 3]`, cut line `2`–`5`): `quarkLineMat … 5 = γ(cvec(−p₂))` but
  `quarkLineD … 5 = momLine 2 p₂`. Every other factor of the chain is the same (current vertices,
  target lines `N = 1`, same `targetFactor`), so at `d = 4` [GE.E26] = −[GE.E13] for this term (a
  tree remainder term with `hasCt = false`, `uvSubsOf = []`, tree shape), whenever `T.amp` is not
  `0`. The per-term route [h116] is then unusable for antiquark targets, and the integrated
  statement ∫ [GE.E13] = lim [GE.15] fails for them unless their remainder integrates to `0`.
  **Decision needed (lead):** (a) recommended: extend the B49 rule to the four-dimensional
  [GE.E10a] (cut slash `propMom (if side (vtx ho) then ho else pair ho)`), which makes the 4-d
  antiquark Born `+x e_f²` as in [GE.E22]; (b) keep [GE.E10a] and change [GE.E22] back (reopens
  B49); no option restricts [R.15c.1].
- Remaining after the decision: (b3)–(b4) the Dirac identity of [h143] (matrix product along the
  chain, `elimN_four`/`contract_four` for the Lorentz labels), (b5) the region terms (pairFactor vs
  Fierz), (iii) bounds and `η`-limits of the pieces at fixed integer `d`.

**Progress (agent-e10a-cutslash, 2026-12-13), issue #80.** The B49 extension to [GE.E10a] is
implemented (see B49); [h144] `antiHandbag_cut_slash` restated: the 4-d and `d`-dim cut slashes
agree; [h145] `antiHandbag_flow_mom` keeps the removed flow sign `p₅ = −p₂`. The `sorry` of
[R.15c.1] is unchanged.
- (b4) started, new file `Graphs/BridgeFour.lean`: [h146]–[h149] at `d = 4` the `l_ε²` part of
  [N.E2] has coefficients `c/(d−4) = 0`, and the output is label-free; [h150]
  `flatMatD_four_extra`: in scheme `r = 2` at `d = 4`, [GE.E24g] = value of the pair elimination
  of the terms without `l̸_ε`, whatever `H.lsq`; [h151] `flatMatD_four_extra_semF`: with the
  labels of each such term paired, that is `Σ semF ℓs (t.1 • wordEnv)` ([N.U10] `elimN_four`).
- **Caveat for (b3)–(b4) (all orders, #51):** `momLine` always emits an `l̸_T` term, with
  coefficient `ltCoeff = 0` at `dir = 0`. A chain term with four or more `momLine` factors (e.g.
  four non-target quark lines) has `ltCount ≥ 4`, so `cdrTermEps` returns `none` and [GE.E24g] is
  `0` at the split `⟨0, L, 0, true⟩`, while [GE.E13] is not. [h150]/[h151] therefore assume the
  pipeline succeeds; `hD` of [h143] needs a count `≤ 3` of `l̸_T` atoms per term (true for the
  one-loop chains seen so far, to be checked per graph class), or a zero-coefficient filter.
- Next: (b3) the `ltCount = 0` part of [GE.E22] (`momLine` at `dir = 0`) evaluates to [GE.E10a]
  (`sqD` = `p²` at `dir = 0`); vertices [GE.E24c] vs `vertexDirac`; then the fibre spin sum of
  `diracSum` as the matrix product along `hs` and [h151] for the photon/gluon labels.

**Progress (agent-r15c1-b34, 2026-12-13), issue #80.** New file `Graphs/BridgeLine.lean`. The
`sorry` of [R.15c.1] is unchanged.
- Goal 1 (b3, line level) **done**: [h152] `fval0 x ts` = value [N.U2] in `rules 4` at `l = 0`;
  [h153] it only sees the `ltCount = 0` terms (the filter of [h150]); [h154]/[h155]/[h158]
  multiplicative for `fmul`, `fone ↦ 1`, `fsmul`, `matLine M ↦ M` ([N.F4]), `momLine ↦ γ(v)`;
  [h156] `ltCoeff t 0 = 0`, `sqD = p²` at `dir = 0`; [h157] `fval0_quarkLineD`: at `dir = 0` the
  `l̸_T`-free part of [GE.E22] is [GE.E10a] (target, cut and propagator lines).
- Goal 2, **flat side done**: [h159]/[h160] value of [GE.E24d]/[GE.E24f] = ordered product
  `∏_{ho ∈ rest.reverse} quarkLineMat ho · (val V(vtx ho) + val CT(ho)) · quarkLineMat h₀`;
  `ctVertexLineD = []` off the ct kinds; [h161] with a common label list `ℓs`,
  `flatMatD H 4 ts = semF ℓs (fval0 · ts) x`; [h162] no inner gluons ⇒ [GE.E24l] is one chain line,
  target entries have coefficient `1`; [h163] `chainMatTD_four_tree`: at `⟨0, L, 0, true⟩`, `d = 4`
  the chain matrix is `semF ℓs` of that ordered product (hypotheses: pipeline `some`, labels).
  Vertices: [h164] `current f` and [h165] `qqg f` (target gluon entry): flat value `c γ(x)` and
  `vertexDirac` entry of `c γ(e)` with the same coupling `c`.
- k ≤ 1 classes: the `k ≤ 1` forward graphs (handbag; one target gluon leg on the chain) have no
  inner gluon lines, at most 2 non-target quark lines (each one `l̸_T` in `momLine`), so every
  term has `ltCount ≤ 2`; labels: `[nH]` (metric, the two `current` vertices) or `[]` (momenta).
  These two facts (the hypotheses `h`, `hc`, `hlen` of [h163]) are not yet proved per class.
- **Remaining for `hD` of [h143]:** (i) the graph side: the fibre sum of `diracSum` over internal
  spin labels equals the matrix product along `hs` (index sums of `Matrix.mul_apply`; quark lines
  `quarkLineMat` [GE.E10], vertices [h164]/[h165]; the target-gluon line `δ` fixes the gluon slot to
  `μT`); photon modes by [h131] (`∑ P^ρ X(e_ρ) = X(P)` by linearity, `−η` vs `semF`'s `η`);
  (ii) discharge `h`/`hc`/`hlen` of [h163] for the `k ≤ 1` chains (`uncrossSplitEps` succeeds
  when `ltCount ≤ 2`, cf. [h146]–[h149]); (iii) b5 region terms, bounds and `η`-limits.

**Progress (agent-e23a-vertexmom, 2026-12-13).** The approved [GE.E23a] change is implemented and
the right `T_{0}Γ_q` vanishes.
- [GE.E23a] `ctVertexLineD`, `.ctQuark`: `momLine t H ho (t.propMom ho H.loops)` →
  `momLine t H ho (t.vertexMom ho H.loops)`. The 4-d [GE.E9] `vertexFactor` already reads
  `vertexMom` (and gives the counterterm vertices coefficient `0`), so no 4-d change. New
  [GE.12d] `Term.vertexMom_eq_propMom` (equal substitutions) and [GE.12e] `Term.vertexMom_base`
  (`rfl` on base terms, `@[simp]`): base-term values (h25/h26/h34 chain matrices, [R.15a.3.p1],
  the LSZ residue) are unchanged; the existing proofs go through with the simp lemma.
- [h153] gains the hypothesis `hv : vertexMom 6 = propMom 6` (supplied in [h155]: vertex `3` and
  line `6` both outside `A`, same projection). Right side, [h159]–[h164]: hard matrix of the chain
  `[0, 2, 4, 6]` is `0` when `propMom 4` is light-like and `vertexMom 6 = propMom 4` ([h159]);
  in `T_{0}Γ` both hold ([h160] conservation at vertex `3`, [h161] projection, [h162] Q-I6);
  [h163] pre-integrand `0`; [h164] `evalD(T_{0}Γ_q^right) = 0`. `hR'` in `Factorize.lean` now
  contains only `card·T_{0}Γ_cur + card·T_{03}Γ_q = 0` on each side.
- Next: goal 2 of agent-p2j-regionvals (values of `T_{0}Γ_cur` [GE.E26d] and `T_{03}Γ_q`
  [GE.E26e], integrability of the projected Born integrand as a variant of [h119], `η` limit as
  [h87]/[h90]).

**Progress (agent-r15c1-spinsum, 2026-12-13), issue #80.** New file `Graphs/BridgeSpin.lean`. The
`sorry` of [R.15c.1] is unchanged.
- Goal 1, abstract spin sums **done**: [h166]/[h167] `sum_fibre_eq_sum_freeSet`: the fibre sum of
  `diracSum` (assignments with `tgtProj σ' = σ`) is a sum over spin functions `s : nH → Fin 4` free on
  `freeHE` (non-target, spinful half-edges) and equal to `spinOf σ` elsewhere (`liftSpin`, `ofSpin4`);
  [h167] one free label summed (`sum_freeSet_erase`), [h168] a label fixed by `δ`; [h169]/[h170]
  `sum_freeSet_pathProd`: summing the junction labels of an alternating product of entries
  (`pathProd`) gives the entry of the ordered matrix product; [h172] `δ`-labels then the chain.
- Goal 1, flat/photon side **done**: [h174] `chainMat4` (ordered product of [h160] with left/right
  photon vectors `uL`, `uR`), vertex shapes `VtxOK` (`current`, or `qqg` with a target gluon entry);
  [h175]/[h176] the [h163] product in mode `pm` is `chainMat4 (pv) (pv)`; [h177] bilinearity in
  `(uL, uR)` (one photon vertex per side); [h178] `diracSum_eq_of_graph`: `hD` of [h143] (for one σ)
  follows from h163's pipeline hypotheses in both modes (labels `[nH]` / `[]`) and the graph-side
  identity `hGraph`: fibre sum of `diracBody` at `(ρL, ρR)` = `chainMat4 (e_ρL) (e_ρR) [A, B]`.
  [h179] `fibreSum_diracBody_eq_prod`: `hGraph` follows from a per-assignment factorization
  `diracBody t (liftSpin σ s) = ∏_{g∈gl} δ(s g, μ g) · pathProd s Ms cs A B` with
  `freeHE = (gl ++ cs).toFinset`, `(gl ++ cs).Nodup`, `|cs| + 1 = |Ms|`, `Ms.prod = chainMat4 …`.
- **Remaining for goal 1:** the per-assignment factorization (hypothesis `hBody` of [h179]) from the
  graph structure: `∏_v vertexDirac · ∏_{h<pair h} lineFactor` regrouped along `hs` (target vertex `1`
  [h137]; chain vertices by [h164]/[h165]; quark lines `quarkLineMat` entries [GE.E10] with colour
  `δ = 1` on colour-admissible σ; target gluon lines `δ(μ, ν)` [GE.E10b]); junctions
  `cs = [hk, pair h_{k-1}, …, h1, pair h0]`, `gl` = chain ends of target gluon lines. Needs the
  incidence facts of `openChain` (each chain vertex has exactly in/out quark half-edges plus the
  photon or one gluon; no other vertices/lines).
- **Goal 2 not started:** discharge for the `k ≤ 1` classes: `VtxOK` per chain vertex (incl. the
  `find?` on the target gluon entries), one `current` vertex per side, `rest.Nodup`,
  `innerGluonReps = []`, pipeline `some` and label counts `[nH]`/`[]` (h163's `h`, `hc`, `hlen`).

**Progress (agent-p2j-regionlimit, 2026-12-13), [R.15a.3.p2j] step 4, pre-integrand level.** File
`Assembly/PartnerIdentityProjected.lean`, [R.15a.3.p2j.h165]–[h177], standard tactics only.
- [h165] hard matrix [GE.E24x] of the left `ctCurrent` chain `[0, 2, 4]` for any term with unit
  insertions at `dir = 0`: `Q_f² · photonChainMat(d, P, propMom 2)` (as h25).
- [h168]/[h170] `T_{03}Γ_q` pieces [GE.E24z4] (chains `[0,6,2,4]` cut `(1,3)` / `[0,2,4,6]` cut
  `(0,2)`): `tr(Q_f² photonChainMat · γ⁻/2) · (−selfRatio(±, k)) · (γ⁺/2)[a, b]`, `k` = line `6`
  (left, `vertexMom 6 = propMom 6`) / line `4` (right, `vertexMom 6 = propMom 4`, h160). The
  `labelsPaired` test [GE.E24z3] is `true` (checked by `simp`). So goal 1's expectation holds at
  the pieces level: outer piece `= −k²/(k² ± iη) γ⁺/2` with the **exact** `k`.
- [h177] `preIntegrandD(T_{0}Γ_cur^left) = (3!6!)⁻¹(4π)⁻¹ Σₓ handbagAmp(k, f, legs) ·
  (projTr(Q_f² handbagMat(propMom 2)) • γ⁺/2)ₓ` via [h43] (colour/target factors equal those of
  the base term: [h172]–[h175]; [h176] the pair-spin contraction).
- **Found (goal 1, `momProj`/`onShellHard` on `hardMap`/`cutJac`):** both projected terms have
  `hardPlus = targetLoop` [RG.11.d13], so [GE.E14m] applies: the hard cut line `2` (plus coeff.
  `±1` after `hardSub`) is left out of `cutJac` (`= |det|⁻¹ = 1`), `ℓ⁺` is replaced by `k̂⁺`
  (`p̂₂ = (q⁺ ± k̂⁺, q⁻, 0)` on shell), factor `π θ(q⁻) |∂k⁻/∂ℓ⁺| /|q⁻|` with
  `|∂k⁻/∂ℓ⁺| = p_T²/(2p⁺²)`. Hence the `(ℓ⁺, ℓ_T)` integral is `∫ dk⁻ d²k_T` of the blob at fixed
  `k̂⁺` (PDF form, both signs of `p⁺`). Integrability (goal 2) is therefore **not** a variant of
  [h119] (`lfDom`): it needs `∫ dk⁻ d²k_T |amp(k̂⁺, k⁻, k_T)| < ∞` from [H3] `decay` at fixed `k⁺`
  (`k² = 2k̂⁺k⁻ − k_T²`), plus the change of variables `p⁺ ↦ k⁻` (two branches `p⁺ ≷ 0`).
- **Next.** (1) Left `T_{03}Γ_q` pre-integrand via [h45] + [h168] (same pattern as [h177]; the
  `amp` of [GE.E26e] with `chs = [[]]`, `a₀ = spin(pair 4)`, `b₀ = spin 0`); right side h177/h45
  analogues ([h44]/[h46], [h170]). (2) The pointwise ratio `(3!6!)/(4!8!) · (−selfRatio)` as [h53],
  then `termEvalDAt` with `hardMap` (new analogue of [h63] for `hardPlus = some j0`) and the affine
  matching [h69]/[h80]. (3) Integrability as above; then [h87] and `δ₁ = δ₂` ([h82]/[h83]).

**Progress (agent-p2j-projint, 2026-12-13), [R.15a.3.p2j] step 4, `T_{03}Γ_q` pre-integrands.** File
`Assembly/PartnerIdentityProjectedQ.lean`, [R.15a.3.p2j.h178]–[h188], standard tactics only.
- Step (1) done, both sides: [h182] / [h187] `preIntegrandD(T_{03}Γ_q) = (4!8!)⁻¹(4π)⁻¹ Σₓ
  handbagAmp(k, f, legs) · ((projTr(Q_f² handbagMat(p̂₂)) · (−selfRatio(±, k))) • γ⁺/2)ₓ`, `k` the
  exact momentum of line `6` (left) / line `4` (right, [h186]: the `ctQuark` vertex sees it by
  [h30]); terms `pairTermLeft` ([h180], `.quark 6 1`) / `pairTermRight` ([h184], `.quark 0 7`).
  Route: [GE.15.pex3]/[pex6] for the chain and cut positions, [GE.E26e] with `chs = [[]]`
  (`List.sections`), [h181]/[h185] `labelsPaired` by `simp`, [h168]/[h170], [h45]/[h46].
  Helpers: [h178] `projTr` linear, [h179] photon split of `projTr` = `projTr(Q_f² handbagMat)`.
- Step (2), left side done: [h183] `preIntegrandD(T_{03}Γ_q^L) = (3!6!)/(4!8!) · (−selfRatio(true,
  k)) · preIntegrandD(T_{0}Γ_cur^L)` when target legs and projected cut momenta agree (as [h53]).
  Right side needs the [h177] analogue for `ctCurrentRight` (not written: [h165]/[h176] analogues
  for chain `[0, 2, 4]` of [R.15a.3.c2]), then the same ratio with `selfRatio false`.
- Step (3) started: [h188] `termEvalDAt` of a term without free loops = `(2π)^{−4} · cutJac ·
  hardMap.2 · preIntegrandD(hardMap.1)` (any `hardPlus`). **Next:** for `T_{0}Γ_cur`, `T_{03}Γ_q`
  (`hardPlus = some j0`): `IsEmpty (FreeLoop _)` and `hardCut _ j0 = some i` (as in [h63]: one
  loop, one cut line), `cutJac = |det|⁻¹ = 1` (the hard cut line is left out of the product), the
  [GE.E14m] factor `π θ(p̂⁻)|slope|/|p̂⁻|` — the same function of `ℓ` for both partners once the
  routings are matched ([h69]/[h80]); then integrability ([H3] `decay` at fixed `k⁺`, change of
  variables `p⁺ ↦ k⁻`), [h87], `δ₁ = δ₂` ([h82]/[h83]), closing `hR'` in `Factorize.lean`.
