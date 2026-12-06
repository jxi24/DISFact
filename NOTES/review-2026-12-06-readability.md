# Review 2026-12-06: readability for physicists, and the all-orders gaps

Requested by the project lead. Two read-only passes over the proof architecture, plus one PR.

**Done in the PR:**
- an `**All-orders:**` paragraph in the docstring of every declaration that is limited to one loop, linking issues #47–#60 (label `all-orders`);
- a proof map in the module docstring of `Main.lean`;
- [P5.1] wired to [P5.1a];
- the [R.1] docstring fix.

**Still open:** the rest of the readability list below. Items marked (c) change a statement or definition, so they need the project lead's approval. (a) means docs only and (b) a proof refactor.

## All-orders gaps (issues, label `all-orders`)

| Issue | Theme | Type of change |
|---|---|---|
| #47 | H4/H5 only for `k ≤ 2` (blocks P5.F and P5; B6) | frozen hypothesis |
| #48 | mixed 4-d formulation: region terms and remainder must become renormalized dim-reg objects (B1) | hypothesis and lemma statements |
| #49 | UV subtractions in `disIntegrand` are one-loop; forests needed | definitions |
| #50 | graph evaluator: one hard loop, one fermion chain | TODO-def bodies |
| #51 | CDR word reduction stops at degree 2 | helpers |
| #52 | single-scale region scale and H5; provisional `T_R` and region order (Q12–Q14) | definitions and H5 |
| #53 | P3, R.15 and P5.1a carry `k ≤ 2` only because of H4/H5 | mechanical, after #47 |
| #54 | `FiniteFor.se_finite` is one-loop | frozen hypothesis |
| #55 | `quarkSelfEnergy` is one-loop and uses the ξ-scaling identity | approved definition |
| #56 | Ward: W.1 only at `j = 1`; P1 for n gluons; non-abelian K-gluon route (B5, Q18) | missing statements |
| #57 | general covariant gauge `ξ ≠ 1` | helpers, residues |
| #58 | one-loop witness, `Z_g = 1`, no all-order non-vacuity statement | witness and statement |
| #59 | dim reg with several regulated loops and inner loops at `r ≥ 1` | DimReg |
| #60 | H3 and contour items marked REVISIT | frozen hypothesis and design |

Already independent of the order: P2 (`Subtraction/Identity.lean`), [P3.A], [P4], [R.13], `FiniteFor.dis_finite` / `pdf_finite`, H2 `Valid`, the counterterm vertex kinds, `disGraphs`, and the signatures of `coeff`, `pdf` and `F`. The region poset is not assumed to be a chain.

## Readability list

1. **(a, done)** **Proof map in `Main.lean`.**
   - The chain is P5.1 → P5.1a → {R.15, P4, P3 → P3.e → P3.A}.
   - P2 enters only through its definitions.
   - P1 and W.1 are not yet used.
   - `docs/blueprint.md` lists P4 as depending on P1; the Lean code doesn't do that yet.
2. **(b, done)** **[P5.1] is proved from [P5.1a]** (with `C := coeff ren` and [A.3]), conditionally on their `sorry`s. `#print axioms` now shows the chain.
3. **(c)** **The main conclusion is written out four times** (P5.F, P5.1, P5, P5.1a), with the error scale spelled out rather than given as `powerScale` [H4.d1]. Suggestion: name the factorized sum `∑_j ∑_a C^{(j)} ⊗ f^{(k−2j)}`, or at least add a `rfl` lemma linking the error scale to `powerScale`.
4. **(c or b)** **Duplicated definitions.**
   - `collinearSubtracted` and `maximalTerms` [RG.15a/b] repeat `collinearPart` and `maximalPart` [P3.A.d1/d2].
   - [RG.15c] re-proves [P3.A.3].
   - Fix: define the region versions through the abstract ones, or add bridge lemmas.
5. **(c, light)** **A name for Collins's `T_R`.** Name the approximator family `regionApprox T Γ x Q : Region Γ → Integrand Γ →+ Integrand Γ`. [RG.13] would then read `C_R Γ = T_R(Γ − ∑ C_{R'} Γ)` literally.
6. **(c)** **The sign device σ in [P3.c]/[P3.d].** It is needed only because `regionScale` and the H5 constants have no sign. Assert `0 ≤ regionScale` or `0 ≤ C`.
7. **(b/c)** **Use `accuracyWeight` [H4.d2] in H5 and [P3.A]**, instead of spelling out `min((λ/Q)^a, (m/λ)^b)`.
8. **(c)** **The H4/H5 binder block appears four times**, with the literal `2`. Factor it into an abbreviation such as "every one-loop DIS graph". This goes with #47.
9. **(b, file move)** **Split `Regions/Hypotheses.lean`.** About 600 of its 700 lines are H3-witness estimates. Moving them out would leave a file holding only H4/H5.
10. **(b)** **Duplicated argument "a pole polynomial with a finite limit vanishes"**, in [R.4] and [W.1a]. Extract one lemma.
11. **(a, done; c open)** **`IsPurePole` [R.1].** The docstring now explains the 0-based index. Making the polynomial-in-`1/ε` form the definition would remove the Fin/zpow plumbing.
12. **(b)** **Graph connectivity.** [G.42b] is [G.42c] with `S = univ`. Name the relation "`a, b ∈ S` joined by a propagator" (`adjIn`), and prove its symmetry once.
13. **(c, trivial)** **[P5.V]:** `Nonempty (ApproximatorBounds …)` wraps a `Prop`, so it can be dropped.
14. **(c, light)** **A named predicate `TargetSubgraph.OnlyFlavor T f`** for the `hflav` hypothesis of [W.1b]/[W.1]. Also name the left/right-of-cut `Bool` in the leg lists.
15. **(b)** **Duplicated helper `(4π : ℂ) ≠ 0`** in [R.16] and [W.0].
16. **(a/b)** **P2:**
    - Point readers of `subtractionTerm` [P2.d1] to [P2.1] (the textbook formula).
    - Say that P2 holds by definition and that the content is in [P2.2] and [P2.4].
    - Merge the identical `rintro` branches in [P2.4].
17. **(a)** **Decision histories bury the formula** in the long docstrings of [G.35], [R.15] and [P4.d1]. Open each with the one-line formula. Say that `F` and `pdf` are junk values unless `FiniteFor` holds.
18. **(a/b)** **Terminology and twin lemmas.**
    - The label "H1" means both Wilson's axioms (now theorem P0b for `radialDimReg`) and per-target finiteness.
    - The IR/UV twin lemmas in `SplitDR.lean` could share one half-plane-parametrized helper.
    - Notation: in `Subtraction/*` the names `T` and `Γ` mean the approximator family and the integrand; elsewhere they mean the target and the cut graph.
