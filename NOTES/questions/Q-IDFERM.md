- **Q-IDFERM: relative sign of identical target quark legs on one side of the cut. DECIDED (a), project lead 2026-12-25 (raised 2026-12-23, agent p3-k2 / lead; caveat already noted in B88).**
  Affects: [GE.E11] `targetFactorEdges`, [G.29g] `amp_exchange`, [GE.E13] `preIntegrand`, [GE.E24t] `multiChainAmpD`, `disGraphs nf 2`.
  Status of the evidence: read from the definitions by hand; nothing below is proved in Lean.

  **Graph** (in `disGraphs nf 2`, four target legs): v = left photon vertex, w = right photon vertex, y = left qqg,
  z = right qqg. Lines: target–v (q_f), v–z cut (q_f), z–target (q_f); target–y (q_g), y–w cut (q_g), w–target (q_g);
  gluon y–z cut. The photon strikes q_f on the left and q_g on the right, final state q_f q_g g.
  `IsDISBase` holds clause by clause; `no_target_leg` holds because {y}, {z} and {y, z} each have two lines to v, w.

  **Problem at f = g.** The two left legs have the same [GE.E11] key (as do the two right legs), so their slots
  follow the half-edge labels. Swapping only the labels of the two left target half-edges gives another labelling of the
  same diagram. `T.amp` changes sign (−1, [G.29g]) and the evaluators have no compensating sign ([GE.E24t]: "No
  fermion-ordering sign"). The two labellings then cancel in the sum over labellings, so this contribution is 0.
  In QCD the swap also permutes the Wick contraction of the quark lines, which gives a second −1: the labellings add.
  For f ≠ g the key separates the legs and there is no problem.

  **What it does not affect:** one-loop graphs (two or three target legs), the graphs of [R.15a.3.p2] and the
  cat's-ears graphs of [R.15a.3.E.h2] (their identical-flavour legs are on opposite sides of the cut). Lead's reading by
  power counting, not proved: with four target quark legs the graph has no leading region, so the leading-power result
  does not depend on it; `F` at order two is what is wrong.

  Options:
  - (a) Multiply the evaluators by the sign of the permutation that the open quark chains induce between the left and the
    right target quark slots (after the [GE.E11] sort). Changes approved definitions ([GE.E13], [GE.E24t]) for graphs
    with two or more open chains; +1 for a single chain. The absolute sign for quark/antiquark legs must be fixed too.
  - (b) Leave the definitions, and document that such contributions cancel.
  Recommendation: (a), as a separate PR after #167. Any "value is invariant under relabelling" lemma for all of `disGraphs` needs (a).

  **Decision (project lead, 2026-12-25): (a), as its own PR.** Form chosen by the lead agent, for review in that PR:
  - `targetFactor` [GE.E11] = `(−1)^c · targetFactorOn …`, with `c` the number of crossings of the open quark chains, each
    chain joining the slot where the flow leaves the target to the slot where it returns, in the order of
    `targetFactorEdges`. In PDF graphs a chain continues through the operator pair. All hadronic and PDF evaluators
    contain `targetFactor`, so [GE.E13] and [GE.E24t] need no change; partonic evaluators have one incoming parton, one chain.
  - One chain: `c = 0`, sign `+1` (quark and antiquark targets, Q-G8 unchanged). So every graph with two or three legs keeps its value.
  - Absolute sign for four or more quark legs: `T.amp` is the correlator with its fields in reverse slot order (right side
    of the cut first), the order [G.29] already states for one pair. Example `[q_f, q_g | q̄_f, q̄_g]`: `c = 1`, sign `−1`.
  - Check: `python3 -B -I scripts/qidferm_check.py` (2 s): the sign equals the explicit Grassmann reordering in 60 000 random
    cases, up to the separate sign Q-CUTSIGN, and is odd under the exchange of identical neighbouring slots.

  **Status (2026-12-25, branch agent-idferm-sign): implemented and proved.**
  - `targetFactor` [GE.E11] = `fermionOrderSign t vT * targetFactorOn …`; sign [GE.E11m], chains [GE.E11j], crossings [GE.E11l]
    in `GraphExpr.lean`. The next line [GE.E11h] is chosen by uniqueness, not by the least label as in `nextQuark`; the two agree
    where a vertex has at most one outgoing quark half-edge of a flavour ([GE.E11h1]). With the least label,
    `targetFactor_unrelabel_of_keys` [R.15a.3.E.h2p12] would fail on malformed graphs, which its hypotheses allow.
  - Sign `+1` for one quark-emitting leg [GE.E11n5] and for at most three target legs [GE.E11n7a].
  - The graph above at `f = g`: sign `−1`, after the exchange of the two left labels `+1` ([GE.E11v5]).
  - For three or more target legs `targetFactor` of a base term does not depend on the labelling ([GE.E11u]), also for legs with
    equal keys, under the hypothesis `LegChainsComplete` [GE.E11s]: every quark leg starts and every antiquark leg ends exactly
    one chain. It holds for every DIS graph (`IsDISBase`, [GE.E11u1]) and every PDF graph (`IsPDF`, [GE.E11u2]).
  - Not covered: Q-CUTSIGN (own PR), and terms with substitutions or a mapped blob leg (the exchange [GE.E11s1] holds for them too).
