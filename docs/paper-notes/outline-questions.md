# Open decisions for the paper outline

Companion to [`docs/paper/outline.md`](../paper/outline.md) (draft v1, 2026-12-03). The outline was
drafted hands-free. Each decision below has a default that the outline already uses; the project
lead settles it. IDs `OQ-n` are for reference in review comments.

## Most important (settle first)

| ID | Decision | Default chosen | Outline section |
|---|---|---|---|
| OQ-1 | Does the paper wait for P5.1 (`dis_factorization_oneLoop`), or go out as a "status + findings" paper? | Write it to work either way; Sections 5 and 6 stand without P5.1 | §9, front matter |
| OQ-2 | Is a witness that H4/H5 and `FiniteFor` hold for some target required before claiming P5.1 is meaningful? (Today no such lemma exists; B15/B19 show they fail for real targets on the real contour / per graph.) | Yes, it blocks §3 | §3.3, audit row 17 |
| OQ-3 | Target venue | Physics journal with a methods slant (e.g. SciPost Physics or CPC); optional ITP/CPP companion; arXiv hep-ph + cs.LO first | front matter |
| OQ-4 | Organize §6 (what formalization found) by a taxonomy of defects (junk values, too-weak, unsatisfiable, wrong combinatorics, under-determined definitions, missing physics) rather than by blocker number | Yes; full blocker table plus 6–7 case studies (B9, B10, B7, B11, B12+B16, B15, B19) | §6 |
| OQ-5 | Level of detail about the AI-agent workflow, and authorship/credit | Roles and process only, no model names or costs; lead as author; AI assistance disclosed per venue policy | §8, abstract |

## Other decisions

| ID | Decision | Default chosen | Outline section |
|---|---|---|---|
| OQ-6 | Run `#print axioms` on every cited declaration before submission and upgrade labels | Yes, pre-submission task; until then "proved (scan)" | §0, App. A |
| OQ-7 | Freeze commit for all numbers | The commit proving P5.1, or a tag after PRs #11–#15 resolve | §0 |
| OQ-8 | Title | Title 1 if P5.1 is proved, else title 2 | front matter |
| OQ-9 | Mention AI agents in the abstract | One factual sentence, last | abstract |
| OQ-10 | Depth of the physics background | Short, aimed at formal-methods readers | §2 |
| OQ-11 | How much of the dim-reg construction to present | One page + appendix | §4.2 |
| OQ-12 | Describe the `GraphExpr` design if PR #14 is still open | Yes, as "design and partial implementation (PR #14)" | §4.3 |
| OQ-13 | Present the scheme constants μ_V² = μ_r² e², μ_Σ² = μ_r² e⁻¹ (PR #13) as results | Only after PR #13 merges and the lead checks them by hand | §5.4 |
| OQ-14 | Formalize `msbarFactor_ratio` / `scheme_independence` before the paper | No; present as an informal remark, flagged | §7 |
| OQ-15 | Rewrite the abstract once P5.1's status is known | Yes (current text says "reduced, by a proved lemma, to two remaining statements") | abstract |

## Claims that could not be verified while drafting

- **Axiom status.** No Lean toolchain was available. Only the items listed in the `PROGRESS.md`
  header (P3.A, H2.v3, H2.v9, H2.v10, H2.v11, R.18, H3.1) are known to be axiom-clean. Everything
  else marked "proved (scan)" comes from a textual dependency scan.
- **"Proved" items that depend on `sorry`.** `remainder_bound` [P3] (TODO-defs in the statement),
  `ct_ctCurrent_eq_ctQuark` [W.1] (uses W.1b), `oneLoop_bound_of_R15_P4_P3` [P5.1a] (uses R.15,
  P4). `PROGRESS.md` lists them as "proved"; the paper must call them conditional.
- **README counts are stale** (249 proved / 145 defs vs. 500 / 216 in `PROGRESS.md`).
- **Collins section and page numbers** are quoted from `NOTES/blockers.md` and `NOTES/questions.md`,
  not checked against the book.
- **"Collins and Rogers (2008)"** (cited via Collins §11.3.2 for the K-gluon remainder): exact
  reference not identified. The paper found by web search (Phys. Rev. D 87, 034018 (2013),
  arXiv:1210.2100) is about TMD definitions and is not the right citation.
- **β-function coefficients** in `scheme-conversion.md` §2: not re-checked.
- **PR content** (#11–#15) is from PR descriptions, not from reading or building the branches.
