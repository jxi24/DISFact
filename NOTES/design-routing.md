# Design: quark lines first in the momentum routing ([GE.7b6], B94 item 4 (A))

Decision: B94 item 4 (A), project lead 2026-12-22. Tags: [D] read from the definitions, [S] script, [P] paper argument, [L] Lean.
Script: `scripts/b94_routing_check.py` (parts 1–3 standard library, `--scan` numpy).

## 1. The change
Only the spanning tree of graphs **without** a cut Wilson line, i.e. every DIS graph (`hasCutWilson_eq_false_of_isDIS`).

| Definition | Old | New |
|---|---|---|
| [GE.7a8] `Canon.isQuarkLine` | | new: quark or antiquark half-edge |
| [GE.7b7] `Canon.quarkSeed` | | new: `nV` sweeps from the root through quark lines with no end at the target |
| [GE.7b6] `Canon.bfsSeed`, no cut Wilson line | off-target pass from `rootInit` | off-target pass from `quarkSeed` |
| [GE.7b6], cut Wilson line (PDF) | two passes without the cut Wilson line | unchanged |
| [GE.7b''] `bfs`, [GE.7c]–[GE.7p'], [GE.7] `routing` | | text unchanged, they read the new tree |

- **Root, changed 2026-12-23 (B127 (A)):** [GE.7a'] is the photon vertex of smallest index among those with a line off the target ([GE.7a9]), else as before. The tables below
  were made with the old root; `scripts/b127_root_check.py` compares both.
- **Why PDF graphs are left alone** (decided by agent): the hard cut [RG.11.d12], [GE.E14n] occurs only in DIS region terms, the prototype behind the
  decision (`route(…, quark_first=True)`) had the pass only in this branch, and the PDF loop variables of B102 then hold unchanged.
- **Why it works** [P]: the root is a photon vertex. If the quark line between the photon vertices and the gluon vertices is off the target, the first pass
  reaches all its vertices, so a gluon joining two of them is not a tree line.

## 2. What must survive
- **Well-formedness.** `up_isTree` [GE.7q.h47] needs only that the seed satisfies the search invariant and contains the root: one more `bfsFrom_inv`,
  `bfsFrom_mono` each. So [GE.7q] (the canonical routing passes its checks) holds for every graph.
- **Q-I6.** `q` runs on its own tree [GE.7c'] `qUp`, which does not read `bfsSeed`. `routing_qAvoids_regionUnion` [GE.7u] is untouched. [S] the `q`
  coefficients are the same in all labellings tried.
- **Relabelling.** The tree still depends on the numbering when two quark paths or two target lines are equally short. Relabelled routings differ by an
  integer unimodular change of loops, as before; the transport lemmas take any routing.
- **Orders 0 and 1.** No routing changes, for any labelling: there the only lines off the target are quark lines (section 3).

## 3. Checks [S]
Kept graphs (Q-TLEG), 200 random labellings (vertices and half-edges) of each.

| | k = 0 | k = 1 | k = 2 |
|---|---|---|---|
| kept DIS graphs / region terms | 4 / 2 | 8 / 4 | 154 / 90 |
| graphs whose routing changes for some labelling | 0 | 0 | 32 (20 with a region) |
| new routing invalid (Kirchhoff, chord count, `q` off the region union), or `q` changed | 0 | 0 | 0 |

- The adjacent (`k = 1`) representatives have two loops through the target, but no gluon off the target: nothing changes.
- **Hard cut line, k = 2.** Old: the cut gluon in the terms of B94 item 4, in half of the labellings. New: never a gluon. In 80 of 90 region terms it is the cut
  quark with both ends in the hard part in all labellings. The other 10 have the same hard line with the old and the new routing:
  - 4 in scope and 2 out of scope with support 0 (a connected piece of the cut graph without a target leg);
  - 2 gluon-channel terms, value 0 by scope: hard or collinear quark (known, B94 item 4: "(A) does not repair");
  - **2 in scope, not zero by these tests:** three cut quark lines and a target gluon on each side, `A = {T}`: see `NOTES/blockers/B107.md`.
- **Hard loop.** For the struck, vertex and rung graphs the chords are one target leg and the gluon in 400 of 400 labellings each.
- **PDF graphs:** routing unchanged; part 1 of `b102_limit_and_loops.py` rerun: 120 of 120 for each graph.
- **Explicit graphs in Lean**: the routing of every graph literal that could be read from the sources of main and #167 (30) is unchanged. Not read: `orderOneWilsonGraph` (PDF,
  unaffected) and `fusionGraph`.
- **Infrared scan:** struck, vertex, rung; `Γ` and all region terms, summed over cuts, 378 directions each: 0 flagged; the control (real cut alone) is flagged.
  This was run for one labelling. In 60 random labellings each, every cut of every term has the same value at the same physical momenta (6480 values, up to a
  constant in `l_T` for virtual cuts, the known [LF.27a] arc constant), largest difference 5e-13 of the term. So the scan covers the others.
  - In half of the struck labellings `q` runs through the gluon (old and new: two equally short paths of [GE.7c']). There the soft point is at `l = ∓q` and the
    double-precision scan cannot resolve it (it flags noise `∼ 1e-14/l_T⁴`); that is why the pointwise comparison is used.

## 4. Users
- Repairs in main: only `up_isTree` [GE.7q.h47] and the `simp` list of `up_pdfTree` (`TreePdfCollins.lean`). Every other proof (P4 at k ≤ 1, witness, examples) compiles
  unchanged, no new `sorry`.
- **PR #167** (branch `agent-p3-k2`, not edited). [S] The routings of `vertexLeft`, `vertexRight`, `selfEnergyLeft`, `selfEnergyRight`, `selfEnergyCutLeft`
  and the `ctQuark`/`ctCurrent` graphs do not change: chords stay `[1, 4]` and `[1]`. Its results stay true, three proofs unfold [GE.7b6] and need a repair:
  - `UVCancelVertexLeftRouting.vertexLeftQ_up`, `UVCancelVertexRightRouting.vertexRightQ_up`: unfold `quarkSeed` too, and one lemma that `isQuarkLine` does not depend on `f`;
  - `RouteTree.lean`: the lemma at line 64 (a tree line recorded by the seed is off the target) gets one more case, the one at line 226 one more `bfsFrom_mono`.
  - Statements there that quantify over labellings and allow a loop-quark chord stay true, some cases become empty.

## 5. Lean lemma [L]
`Graphs/QuarkFirst.lean`: [GE.7b8] a vertex reached by the quark pass has a quark line off the target as its up half-edge; [GE.7b9] a line that is not a
quark line and joins two such vertices is a chord, for every labelling.

## 6. Open
- A Lean lemma (from [GE.7b9]) that `hardCut` is the struck quark line for the kept k = 2 region terms.

Later (2026-12-23): the counts of region terms above (90) are those before the clause [RG.5b]; now 58 (`B107.md`). With it the hard cut line is the hard quark in every labelling for all in-scope region terms; only the 2 gluon-channel terms (0 by scope) still depend on the labelling [S, 40 labellings].
