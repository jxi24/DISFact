<!-- section: Open from Agent I, approximators (2026-12-03; `NOTES/blockers/B18.md`) -->
- **Q-I1 — representation the approximators act on. DECIDED (lead, 2026-12-03): S1** (`GraphExpr Γ`, owned by G; B18). [RG.11] `approx` is typed as a
  linear map on traced scalar integrands, which cannot express the collinear projection
  `k → (k⁺, 0, 0_T)` in `H` only, the `γ⁺γ⁻/4` projector or the K-gluon replacement (B18 §1).
  Options: (S1) structured integrands `GraphExpr Γ` with `eval`/`evalD` (recommended); (S2)
  chain-indexed approximated integrands; (S3) keep the type (not recommended).
  (`approx`, `regionTerm`, `regionBefore`, `regionRemainder`, `collinearSubtracted`,
  `maximalTerms`, `regionTermValue`, G.34, G.35)
