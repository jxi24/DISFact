<!-- section: Open from Agent M, B12 report (2026-12-03; `NOTES/report-agent-M-B12.md`) -->
- **Q-G6 — how `evalD` [GE.15] realizes `d`-dimensional numerators. DECIDED (project lead,
  2026-12-03, PR #14): option (a), CDR at the word level.** Build N's `DiracWord` with symbolic
  `l_T`, reduce `l̸_T X l̸_T ↦ (l_T²/(d − 2))·sandwich_T(X)` before evaluating in
  `DiracModelD.rules d`; target-leg indices stay 4D; N owns the reduction lemma. Original question: `termEval` (`d = 4`) sums explicit `Fin 4` Dirac and Lorentz components. In
  `evalD` that is not enough for CDR, which Q-M3 needs and the textbook MS-bar coefficient
  functions assume:
  - loop-internal Lorentz contractions on one fermion line need N's `sandwich`
    (`DiracModelD.contract d`, `γ^μ X γ_μ` over `d` dimensions);
  - after the `l⁻` integral the transverse loop momentum appears as `l̸_T … l̸_T` inside the
    traces. Its angular average must be `l_T^i l_T^j → δ^{ij} l_T²/(d − 2)`, i.e. a transverse
    sandwich over `d − 2` dimensions (`γ_T^i X γ_{T,i} = γ^μ X γ_μ − γ⁺Xγ⁻ − γ⁻Xγ⁺`). An explicit
    2D average gives `/2` instead. The difference is `O(ε)` times poles: a finite scheme change.

  Options:
  - **(a) CDR at the word level (recommended).** Build each term's numerator as N's `DiracWord`
    with the transverse loop momentum symbolic, then reduce `l̸_T X l̸_T ↦ (l_T²/(d − 2))·sandwich_T(X)`
    by word rewriting before evaluating in `DiracModelD.rules d`. Target-leg indices stay 4D
    (Q17), and so do contractions between different chains: at one loop in DIS, only the target
    gluon of `γ*g → qq̄` contracts across lines, and it is 4D anyway. Cost: a symbolic layer
    (word rewriting plus a reduction lemma), on the order of N's chain file.
  - **(b) A four-dimensional-numerator scheme** (FDH/DRED-like): explicit 4D numerators, with
    only the radial measure continued. It is simple, but it is not MS-bar CDR. It needs explicit
    scheme-conversion terms, and it breaks the match with the textbook `C⁽¹⁾`.
  - **(c) Phase C only:** `evalD` delegates the one-loop topologies to H's closed forms (tests
    only per decision 1B, so this would reverse 1B for evalD).
  (GE.15, G.34, G.36, Q-M3)
