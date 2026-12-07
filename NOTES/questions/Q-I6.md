<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-I6 — routing of `q`. DECIDED (project lead, 2026-12-04, PR #24); AMENDED (project lead,
  2026-12-04, #24 and #11); owner: the graph-values agent.** *Amendment:* the canonical routing
  [GE.7c'] searches for `q`'s path only through lines that touch no vertex of any region's `A(R)`
  (old: through all lines). That gives one routing for all regions, so `Γ` and every `C_RΓ` share
  one set of loop variables. To prove: some photon–photon path avoids `⋃_R A(R)` for every graph
  in `disGraphs th.nf k`, `k ≤ 2`, then `QAvoids (A R)` for every region. If some one-loop graph has
  no such path, stop and report before falling back to the per-region routing [GE.7p'].
  *Original decision:* G proves the
  general routing lemma: `QAvoids (A R)` for every region `R` of every graph in
  `disGraphs th.nf k`, `k ≤ 2`, for G's canonical routing (by `decide` over the finite one-loop
  list, if practical). Due before Agent I attempts P4.d1.2. Until then, I uses [RG.11.7]
  `vertexMom_momProj_attach` under the `QAvoids` hypothesis. (The question itself is on #11,
  `agent-i-approx`.)
  - **Finding (G, 2026-12-04): as stated, the lemma is false for the current canonical routing.**
    [GE.25d] `canonicalRouting_vertexCorrLeft_not_qAvoids`, proved by `decide`: a labelling of the
    left vertex correction, in `disGraphs nf 2` ([GE.25b]) with region `{target}` ([GE.25c]),
    whose canonical routing puts `q` on a half-edge at the target.
    - The cause: the `q` path [GE.7c'] is a breadth-first search through *all* lines, and each
      sweep visits half-edges in index order. So whether `q` passes the target depends on the
      labelling, and `disGraphs` contains every labelling.
    - Proposed fix (G's own definition [GE.7c'], no approved statement changes): search for `q`'s
      path only through lines with no end at a vertex of any region's `A`. Then the lemma reduces
      to a combinatorial fact: **some photon–photon path avoids `⋃_R A(R)`**. Each `H(R)` is
      connected and contains both photon vertices, but the intersection over all regions need not
      be connected, so this is not automatic.
    - G is working on that fact. Until it is proved, Agent I keeps the `QAvoids` hypothesis
      ([RG.11.7]).
    - **Per-region alternative, proved (G, 2026-12-04).** [GE.7p'] `canonicalRoutingAvoiding Γ S`
      searches `q`'s path only through lines with no end in `S`. [GE.7s]
      `canonicalRoutingAvoiding_qAvoids` (all graphs, all `k`, no `sorry`): whenever it exists, it
      satisfies `QAvoids S`. `Term.route` is per term, so a region term for `R` can carry
      `canonicalRoutingAvoiding Γ (A R)`, and [RG.11.7] then applies with no hypothesis.
      - What remains is existence (`isSome`). It is the GE.7q argument with the `q` search
        restricted to `H(R)`, which is connected and contains both photon vertices ([RG.5]).
      - Example: [GE.25e] on the counterexample graph.
      - **Needs the lead's decision:** the decision text says "for G's canonical routing". The
        per-region routing changes which routing region terms use, though not any approved
        statement.
  - **Done (graph-values agent, 2026-12-05, branch `agent-g-qi6`).** [RG.D14]
    `IsDIS.photon_path_avoids`: for every DIS graph with `gPower ≤ 2` some photon–photon path
    avoids `⋃_R A(R)` (general combinatorial proof, no `decide`). [GE.7] `routing` now first tries
    `canonicalRoutingAvoiding Γ Γ.regionUnion` ([RG.D8], computable via the Bool region test
    [RG.D7]); else a routing whose `q` flows along that path ([GE.7t], from any routing). [GE.7v]
    `routing_qAvoids`: `QAvoids (A R)` for every region of every graph in `disGraphs nf k`,
    `k ≤ 2`, with no `sorry` and no existence hypothesis (if no routing exists the claim is
    vacuous). (Lost on `main` in 684d90e, restored 2026-12-06 on `lead/restore-qi6`.)
