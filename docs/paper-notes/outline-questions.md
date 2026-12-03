# Outline: decisions for the project lead

Each item is marked `[DECISION Dn: …]` in `docs/paper/outline.md`, which uses the default until you change it.
D1 matters most.

| ID | Question | Default chosen |
|---|---|---|
| D1 | how to present vacuity risk, and whether to hold submission until a nonzero target satisfying H3–H5 exists | state the risk in §1, §3 and §9; claim no non-vacuity beyond the table in §3.4. |
| D2 | paper scope | status/methods paper ("framework, verified core, what formalization found"), submitted before P5.1 is proved; titles 2 or 3. |
| D3 | venue | a physics journal open to methods papers (JHEP or SciPost Physics), with an arXiv hep-ph primary and cs.LO cross-list. |
| D4 | authorship, and how AI assistance is disclosed | human authors only, with a methods section and an explicit disclosure statement per venue policy. |
| D5 | how much textbook background | two pages, pointing to Collins. |
| D6 | discuss fixed μ as Q → ∞ (C is then evaluated at μ/Q → 0) | state it plainly as the formal statement's form and note the log^N allowance. |
| D7 | may the paper say "exactly the standard inputs"? | no; say "intended to encode the standard inputs; under expert review". |
| D8 | include PR results in the paper | only once merged; keep this subsection as a placeholder. |
| D9 | which blockers get full treatment | B9, B10, B11, B12/B16, B7, B15/B19 in the text; the rest in a table. |
| D10 | attribution of "found by formalization" | separate three modes: found by Lean proof/counterexample; found by review while stating; known from the literature. |
| D11 | cite the project lead's thesis appendix for the coupling re-expansion | yes, after checking the reference. |
| D12 | name models/tools and give effort or cost figures | name the model as in commit trailers; no cost figures (none recorded in the repo). |
| D13 | mention D. Soper by name as consulted/pending | "expert questions open" without naming, until he agrees. |
| D14 | priority claim | none. |
| D15 | archive and license for the cited snapshot | tagged release plus Zenodo DOI. |

## Inconsistencies found while drafting (docs and status; nothing changed)

1. `README.md` status counts (249 proved, 145 definitions) are older than `PROGRESS.md` (500 proved incl. dependent ones, 216 definitions).
2. `README.md` lists the convolution algebra as proved; only `conv_deltaOne` and `conv_zero` exist.
3. `docs/blueprint.md` says CI runs `#print axioms`; the CI workflow only builds.
4. `docs/blueprint.md` mentions a `leanblueprint` source that is not in the repo.
5. `PROGRESS.md` marks `ct_ctCurrent_eq_ctQuark` and `oneLoop_bound_of_R15_P4_P3` as proved; both call `sorry` theorems.
6. `README.md` calls P3 proved "from H4/H5"; for DIS graphs it still depends on TODO-defs (only the abstract P3.A is axiom-clean).

## Not verified

- No Lean build or `#print axioms` was run. Labels "proved" (without ✓) rest on `PROGRESS.md` and grep.
- Results on PRs #11–#15 are as reported in their descriptions.
- Whether any nonzero `TargetSubgraph` satisfies H3–H5 together (D1).
- Collins section and page references are copied from repo notes, not checked against the book.
- Bibliographic data marked `[CITE?]`.
