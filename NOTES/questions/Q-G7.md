<!-- section: Open from Agent M, B12 report (2026-12-03; `NOTES/report-agent-M-B12.md`) -->
- **Q-G7 — crossed Lorentz contractions in `evalD` [GE.15]. DECIDED (project lead, 2026-12-04,
  relayed): option (a).** Crossed pairs are un-crossed symbolically in the word layer with
  `{γ^μ, γ^ν} = 2g^{μν}`, then evaluated as nested `sandwich`es; Agent N owns the reduction.
  Original question:
  Word-level CDR (Q-G6 (a)) evaluates a `d`-dimensional contraction as N's `sandwich`
  `γ^μ X γ_μ` (`DiracModelD.contract d`), which is valid only for **nested** pairs: `contract d`
  does not commute with left multiplication. In the one-loop DIS cut graphs, the photon pair
  (contracted with the `F_i` projector across the cut) and the gluon pair sit on the same fermion
  line. In the real-emission interference graphs (ISR·FSR*) they are **crossed**:
  `γ^ν … γ^ρ … γ_ν … γ_ρ`. The same holds for the vertex-correction graph with the photon pair. Also,
  the tree graphs need the `d`-dimensional photon contraction, because at `k = 2` the counterterm
  graphs are pole × tree, so the tree's `O(ε)` part counts. So `termEvalD` cannot reuse the
  four-dimensional `termEval`, even for trees. Options:
  - **(a) Un-cross symbolically (recommended):** extend N's word layer with a reduction that
    moves one `γ` of a crossed pair across the other pair using `{γ^μ, γ^ν} = 2g^{μν}` until all
    pairs are nested, then evaluate with `sandwich`. It is a finite rewriting with a correctness
    lemma for every `DiracTraceRules d`; size about N's CDR file.
  - **(b) Photon indices in four dimensions:** contract the photon pair with the `F_i` projector
    in `d = 4` and keep only the loop gluon `d`-dimensional (HV-like for the external photon).
    Simpler, but a scheme change for `C⁽¹⁾`: the `O(ε)` projector terms times the collinear poles
    differ from the textbook CDR `C⁽¹⁾`. It would need a conversion lemma.
  - **(c) A model of `DiracTraceRules d` in which `contract` is a genuine trace contraction**
    (infinite-dimensional Clifford algebra), so contractions commute with multiplication and
    crossed pairs need no rewriting. This is the mathematically cleanest option, but a research
    project.
  (GE.15, G.34, G.36, Q-G6)
