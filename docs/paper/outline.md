# Paper outline: DISFact

Status: **outline draft v1** (2026-12-03), written from `main` at `0c64e09` and open draft PRs #11–#15.
This is an outline, not prose. Every `[DECISION: …]` is also listed in
[`docs/paper-notes/outline-questions.md`](../paper-notes/outline-questions.md); every `[CITE?]` is a
candidate reference that still has to be checked.

## 0. How to read the status labels

The paper must not overclaim. This outline uses five labels:

| Label | Meaning | How it was checked |
|---|---|---|
| **proved★** | Proved; `#print axioms` shows only Lean's three standard axioms | Recorded in the `PROGRESS.md` header (axiom check of 2026-12-02) |
| **proved** | No `sorry` in its own proof, and a textual dependency scan found no dependency on a `sorry` theorem or a TODO-def | `PROGRESS.md` + a grep-based scan in this session (no Lean toolchain was available; this is **not** `#print axioms`) |
| **proved (cond.)** | No `sorry` in its own proof, but it uses a `sorry` theorem or a TODO-def, so it is a verified *implication*, not a result | `PROGRESS.md` + scan; listed explicitly |
| **sorry** / **TODO-def** | Stated, proof missing / definition body is `sorry` | `PROGRESS.md` |
| **PR #n (in progress)** | In an open draft PR, not on `main`, not reviewed | GitHub PR description |

`PROGRESS.md` itself uses "proved" for "no `sorry` in this declaration's body". The paper should
use the stricter labels above.
`[DECISION: Run a full `#print axioms` sweep on every declaration cited in the paper before submission and replace "proved" with "proved★" where it holds — default chosen: yes, as a pre-submission task; the outline uses the weaker label until then.]`

**Counts on `main` (`PROGRESS.md`, 2026-12-03):**
- 500 theorems/lemmas proved (490 theorems + 10 lemmas); 13 theorems with `sorry`;
- 216 complete definitions (incl. 27 structures, 11 abbrevs, 4 inductives, 4 instances);
  11 definitions with a `sorry` body (TODO-def);
- about 11.8k lines of Lean in `DISFact/`. Lean/Mathlib `v4.36.0`.
- The README still says "249 proved / 13 sorry / 145 defs / 11 TODO-def"; those numbers are out of
  date. Use the `PROGRESS.md` numbers, regenerated at the freeze point.

`[DECISION: Freeze point for the paper's numbers — default chosen: the commit on which P5.1 is proved, or, if the paper goes out earlier, a tagged commit on main after PRs #11–#15 are resolved.]`

---

## Front matter

### Candidate titles
1. *Formalizing collinear factorization for deep-inelastic scattering in Lean 4: what is proved, what is assumed, and what was wrong*
2. *A machine-checked subtraction argument for DIS factorization, conditional on named analytic hypotheses*
3. *DISFact: leading-twist factorization of inclusive DIS in Lean 4 and Mathlib*
4. *What a proof assistant finds in a factorization proof: inclusive DIS in Lean*
5. *Conditional formal verification of the Collins–Soper–Sterman subtraction method*

`[DECISION: Title — default chosen: 1 if P5.1 is proved by submission; 2 if not (it does not promise a finished theorem).]`

### Draft abstract (one paragraph)

> Factorization theorems underpin every prediction for hard processes at hadron colliders, but
> their proofs combine graph combinatorics, renormalization and delicate analytic estimates, and
> are rarely checked line by line. We report DISFact, a Lean 4 + Mathlib formalization of
> leading-twist collinear factorization for inclusive deep-inelastic scattering, following the
> Collins–Soper–Sterman subtraction method as presented in Collins's *Foundations of Perturbative
> QCD*. The analytic inputs — renormalizability in MS-bar, collinear scaling of the target,
> leading-region power counting and approximator accuracy — enter as five explicit hypotheses
> (H1–H5), stated as Lean structures rather than axioms, so every theorem is visibly conditional.
> We prove the subtraction identity for an arbitrary finite poset of regions, the power
> suppression of the remainder from the one-loop hypotheses, a construction of dimensional
> regularization by radial continuation with its master integrals, a model of the d-dimensional
> Dirac algebra for every complex d, and supporting light-cone, colour and convolution algebra
> (about 500 machine-checked lemmas). The one-loop main theorem is reduced, by a proved lemma, to
> two remaining statements whose proofs await the Feynman-rule graph values. The formalization
> also found that several first statements of the hypotheses were false or vacuous — for example,
> a pure-pole condition that forced all MS-bar counterterms to vanish, a target decay condition
> too weak for the tree-level PDF to exist, and a non-chain region order at one loop — and we
> describe each defect and its fix. The work was carried out by a physicist directing several
> AI agents against a single written blueprint, with every change reviewed through pull requests.

`[DECISION: Whether to mention the AI-agent workflow in the abstract — default chosen: one sentence, factual, last.]`
`[DECISION: Abstract must be re-written once P5.1's status is known; the sentence "reduced, by a proved lemma, to two remaining statements" is true today (P5.1a) and must be updated.]`

### Target venue options
`[DECISION: Venue — default chosen: a physics journal with a methods slant (e.g. SciPost Physics or Computer Physics Communications) for the main paper, with a shorter formalization-focused companion for ITP/CPP if the Lean engineering warrants it. Alternatives: JHEP/PRD (physics audience, less room for the formalization detail); ITP or CPP (formal-methods audience, less room for the physics); a single arXiv preprint (hep-ph + cs.LO cross-list) before choosing.]`

---

## 1. Introduction

**Purpose.** Explain why one would formalize a factorization proof, and what "conditional on
named analytic hypotheses" buys: a precise, checkable separation between what is proved and what is
assumed.

**Key claims**
- Factorization proofs (CSS; Collins 2011, ch. 10–11) mix three kinds of reasoning: graph
  combinatorics (regions, subtractions, Ward identities), algebra (Dirac/colour, renormalization,
  convolutions) and analysis (power counting, contour deformation). Collins himself notes (§10.7,
  as cited in `README.md`/`NOTES/questions.md` Q10) that the all-order region argument is not
  fully rigorous in the literature.
- DISFact proves the combinatorial/algebraic core in Lean and states the analytic inputs as five
  hypotheses (H1–H5) that a QCD expert can read and judge (`docs/blueprint.md`, "Purpose and
  scope").
- Hypotheses are `structure`s, never `axiom`s: the theorem is visibly conditional, and cannot
  introduce an inconsistency (blueprint, "Design choices"; `CLAUDE.md` ground rules).
- The quantifier order `∃ C, ∀ T` encodes universality: coefficient functions are chosen before
  the target (`README.md`, "Why the quantifier order matters").
- A main empirical finding: writing the hypotheses in a proof assistant exposed several statements
  that were false or vacuous as first written (Section 6). This is the paper's most
  physics-relevant result.
- Honest status up front: the main theorem `dis_factorization` is **not** proved; the one-loop
  milestone `dis_factorization_oneLoop` is not proved; what is proved is listed in Section 5.

**Lean evidence.** None (framing section). Point to Table 5.1 and the claims audit (Section 11).

**Figures/tables**
- Fig. 1: one-picture summary — the chain P0/P1/P2/P3/P4 → P5 with hypotheses H1–H5 entering,
  each box coloured by status (proved★ / proved / cond. / sorry / TODO-def).
- Table 1: "proved vs. assumed vs. open" at a glance (three columns).

**Open items blocking this section.** The headline claim depends on P5.1's status at submission.

---

## 2. Physics background

**Purpose.** Give a non-expert (formal-methods reader) enough DIS and factorization to follow the
statement, and tell the physicist reader which parts of the CSS argument are combinatorial,
algebraic or analytic.

**Key claims (with sources in the repo)**
- Process: e + h → e + X, one-photon exchange, unpolarized target, massless QCD, MS-bar,
  leading power in m/Q, order by order in α_s (`README.md`; blueprint "In scope (v1)").
- Hadronic tensor and the F₁/F₂ decomposition; exact Nachtmann kinematics with q_T = 0; LO
  `F₂ = x Σ e_q² (f_q + f_q̄)`, `F₁ = F₂/2x` (Q9).
- Operator definition of the PDF with a light-like Wilson line along n = (0,1,0_T); Collins's
  normalization (Q7).
- The CSS subtraction argument: regions R of each cut graph, approximators T_R,
  `C_R Γ = T_R(Γ − Σ_{R'<R} C_{R'} Γ)`, remainder `r(Γ) = Γ − Σ_R C_R Γ` (blueprint P2; Collins
  eq. (10.5) as cited in `NOTES/blockers.md` B1).
- The "target subgraph" device: the theorem holds for every abstract target amplitude obeying H3,
  graph by graph (`README.md`, "What target means").
- Split of the proof into kinds (Table 2.1):
  - combinatorial: region poset, subtraction identity (P2), finiteness of graph sets, Ward
    identities at graph level (P1);
  - algebraic: Dirac/colour traces, MS-bar pole parts, convolution algebra, coupling
    re-expansion, scheme conversion;
  - analytic: dim reg construction (P0), power counting (H4), approximator accuracy (H5),
    contour deformation (B15), remainder bound P3 (analytic *step*, but proved from H4/H5).
- Perturbation theory without convergence: every quantity is a sequence in the order; products
  are Cauchy products; the series is never summed (blueprint "Design choices").
- Orders count powers of g_s/(4π) (Q-D6), so odd orders (one extra target gluon, O(g) Wilson-line
  term) appear; C⁽ʲ⁾ and Z⁽ʲ⁾ stay indexed by a_s = α_s/(4π) (Q3).

**Lean evidence.** Definitions only: [R.12] `DISFact.F`, [R.11] `DISFact.pdf`, [R.8]
`DISFact.conv` (def; scan: clean), [G.29] `TargetSubgraph`, [RG.6] `Region`, [P2.d1]
`Subtraction.subtractionTerm`.

**Figures/tables**
- Fig. 2: handbag graph and one-loop real-emission graph with their regions (the Lean examples
  [G.43] `handbag`, [G.44] `realEmission`, [RG.ex2] `realEmission_regions`).
- Table 2.1: combinatorial / algebraic / analytic split, with what DISFact proves vs. assumes in
  each.

**Open items.** None blocking; keep it short (≈2 pages).
`[DECISION: Depth of the background section — default chosen: short, aimed at formal-methods readers; physicists are referred to Collins ch. 6–8, 10.]`

---

## 3. The formal statement

**Purpose.** Present `dis_factorization` and the one-loop milestone `dis_factorization_oneLoop`
exactly as in Lean, with H1–H5 stated informally beside their Lean form, and argue that the
hypotheses are the standard inputs and are not vacuous.

### 3.1 The theorems

| ID | Lean name | Scope | Status |
|---|---|---|---|
| P5.1 | `DISFact.dis_factorization_oneLoop` | k ≤ 2 (powers of g_s/4π), Feynman gauge | **sorry** |
| P5.F | `DISFact.dis_factorization_feynmanGauge` | all k, Feynman gauge | **sorry**; blocked (B6) |
| P5 | `DISFact.dis_factorization` | all k, general covariant gauge | **sorry**; blocked (B6) |
| P5.1a | `DISFact.oneLoop_bound_of_R15_P4_P3` | P5.1 for one instance, from R.15, P4, P3 | **proved (cond.)** — uses R.15, P4 (sorry) and TODO-defs |

- Code listing 1: the Lean statement of `dis_factorization_oneLoop` (from `DISFact/Main.lean`,
  verbatim), annotated with the H-labels as in the source comments.
- Key features to explain, each tied to a decision:
  - `∃ C, (∀ j i a rr rf, (C …).Regular) ∧ ∀ T …` — universality; `CoeffFn.Regular` = δ + plus
    distribution + regular part (Q15).
  - `radialDimReg` is fixed in the statement, not an abstract functional (B11 decision (a)).
  - `0 < μr`, `0 < μf` (Q16, B2); separate scales; Cauchy product over `j ≤ k/2` (Q-D6).
  - `x : Ioo 0 1`; error `O((m/Q)^p log^N(Q/m))` via Mathlib `IsBigO` at `atTop`.
  - Complex dimension `d : ℂ` (Q0).

### 3.2 The hypotheses, informal vs. Lean

| | Informal content | Lean | Kind | Per target? |
|---|---|---|---|---|
| H1 | Dim reg by radial continuation (a construction, P0); renormalized graph sums and the off-shell quark self-energy are finite as ε → 0 | `radialDimReg` (def) + [H1.fin] `MSbarScheme.FiniteFor T` (fields `dis_finite`, `pdf_finite`, `se_finite`) | construction + finiteness hypothesis | `FiniteFor` per target (B10) |
| H2 | MS-bar counterterms and PDF kernel Z are `S_ε^j` × pure pole near ε = 0 | [H2] `MSbarScheme.Valid` (`ct_none`, `ct_msbar`, `Z_zero`, `Z_msbar`), using [R.1a] `IsPurePoleNear` | scheme property | no (scheme only) |
| H3 | Target support 0 < Σk⁺/P⁺ ≤ 1, per-leg `|k⁺| ≤ P⁺`, momentum conservation across the cut, decay faster than any power in `|k⁻|P⁺ + k_T²` on scale m² | [H3] `TargetSubgraph.CollinearScaling` | definition of the target class | — |
| H4 | Envelope E ≥ 0 per graph; ∫ min((λ*/Q)^a,(m/λ*)^b) E dμ_cut is power suppressed; k ≤ 2 | [H4] `LeadingRegions.InclusiveDIS ren T` | analytic hypothesis | yes |
| H5 | Pointwise a.e. accuracy of collinear and hard approximators relative to E; integrand and remainder integrable; multi-scale (one scale per region); k ≤ 2 | [H5] `ApproximatorBounds ren T hLR` | analytic hypothesis | yes |

- Code listing 2: `ApproximatorBounds` and `LeadingRegions.InclusiveDIS` field signatures
  (`DISFact/Regions/Hypotheses.lean`).
- Map each to the standard source named in the blueprint table: Wilson 1973 / Collins 1984 (H1,
  H2), BPHZ/Zimmermann (H2), Collins 2011 target-jet properties (H3), Libby–Sterman 1978 and
  Collins §10.7 (H4), Collins §§10.1, 10.7 (H5). `[CITE?]` for each.

### 3.3 Non-vacuity

**Key claims**
- H3 is satisfiable: **[H3.1]** `DISFact.exists_collinearScaling_nontrivial` — **proved★**, witness
  [H3.1.d1] `gaussTarget` (Gaussian amplitude times support indicators), using [H3.1.a]
  `exp_neg_le_mul_rpow`.
- H2 is satisfiable by non-zero counterterms: **[H2.v10]** `isPurePoleNear_div_msbarFactor_pow`
  — **proved★**; **[H2.v11]** (`S_ε/ε` satisfies the order-1 clause) — **proved★** (per the
  `PROGRESS.md` header).
- The Dirac-algebra hypothesis used in graph values is consistent for every d ∈ ℂ:
  [F1.M.5] `DiracModelD.rules` — def; existence lemmas `diracTraceRules_nonempty`,
  `diracTraceRules_exists` — proved (scan: clean) (B14).
- The graph sets are not empty and count each graph once: [G.43d] `handbag_mem_disGraphs`,
  [G.44d] `realEmission_mem_disGraphs`, [G.43f] `handbagFlip_not_isDIS` — proved.
- **Not yet shown:** that H4/H5 (and `FiniteFor`) hold for *any* target. The review of
  2026-12-02 proposed "a toy model of H4/H5 for the handbag" (`NOTES/review-2026-12-02.md`, item 3).
  B15 records that for targets with timelike legs H4/H5 are unsatisfiable on the real contour,
  which is why `disIntegrand` is defined on a deformed contour (decision (b′), REVISIT). Until an
  H4/H5 witness exists, P5.1 could in principle be vacuous. **The paper must say this.**
  `[DECISION: Is an H4/H5 + FiniteFor witness (e.g. the partonic/phase-C target or a handbag-only toy) required before the paper claims P5.1 is meaningful — default chosen: yes, list it as a blocking item for Section 3.]`

**Argument that the hypotheses are "the standard inputs"** (for the physicist reader)
- H1/H2: renormalizability of QCD and of the PDF operator, which DISFact does not attempt
  (all-order H2 = BPHZ, "multi-year, not planned", `NOTES/design-hypotheses-roadmap.md`).
- H3: Collins's target-jet properties plus infinite-momentum-frame support (Jaffe 1983 `[CITE?]`).
  Decay faster than any power is stronger than strictly needed at one loop; it was chosen with pp
  in mind (B10, Q11). Open question for Soper (Q11).
- H4/H5: Libby–Sterman power counting plus approximator accuracy, stated in the weakest form from
  which P3 still follows (multi-scale, B7). All-order form open (Q10, Q14).

**Open items.** H4/H5 witness (above); Soper sign-off on H3/H4/H5 (blueprint milestone 1,
"Statement frozen", is not yet reached).

---

## 4. Formalization architecture

**Purpose.** Describe how the physics is encoded, module by module, with the key design decisions.
Keep engineering detail proportional to what a reader needs to trust the statement.

### 4.1 Module layout
- Table 4.1 (from `README.md` "Repository layout"): `Foundations/`, `DimReg/`, `Graphs/`,
  `Regions/`, `Subtraction/`, `Ward/`, `Renorm/`, `Assembly/`, `Main.lean`, `Examples/`; per
  module: lines, #proved, #sorry, #TODO-def. From `PROGRESS.md` by directory:

  | Module | proved | sorry | TODO-def | complete defs |
  |---|---|---|---|---|
  | DimReg | 331 | 3 | 0 | 94 |
  | Foundations | 76 | 0 | 0 | 32 |
  | Regions | 29 | 0 | 2 | 24 |
  | Subtraction | 20 | 0 | 0 | 7 |
  | Renorm | 17 | 2 | 1 | 16 |
  | Graphs | 17 | 0 | 6 | 43 |
  | Ward | 7 | 1 | 0 | 0 |
  | Examples | 2 | 0 | 0 | 0 |
  | Assembly | 1 | 4 | 2 | 0 |
  | Main | 0 | 3 | 0 | 0 |

- Fig. 3: module dependency graph (generate from imports).
- Every declaration carries a blueprint ID in its docstring; `PROGRESS.md` is generated from the
  tags (`scripts/progress_table.py`). Mention as a traceability device.

### 4.2 Dimensional regularization
- **Construction, not axiom** (B11 decision (a)): `radialDimReg` [P0] continues only the
  transverse (Euclidean) directions; k⁺, k⁻ stay real integrals with `+i0`; no Wick rotation.
- Radial continuation with **separate IR and UV continuation**, each from its own half-plane,
  split at every singular point (B3 decision and amendment; `NOTES/design-dimreg.md` §4).
  Scaleless integrals vanish as 1/ε_IR − 1/ε_UV.
- Wilson's axioms [H1] `DimReg.WilsonAxioms` are a *property to prove* of the construction:
  [P0b] `radialDimReg_wilsonAxioms` — **sorry**; [P0a.4] `radialDimReg_eq_lebesgue` — **sorry**.
- `ε`-continued endpoint integrals for the l⁺ variable: [P0.E2.d9] `endpointDR`, with agreement
  with Lebesgue [P0.E2.b6] and meromorphy [P0.E2.b9] — proved.
- Complex masses with `i0` (E1): [P0.E1.13] `tendsto_tadpoleC_boundary`, [P0.FP.E18]
  `tendsto_radialDimReg_radialProductC_boundary` — proved (scan: clean).
- d-dimensional Dirac algebra: `DiracTraceRules` with d-dimensional contraction fields (B8,
  following Peskin–Schroeder App. A.3–A.4 `[CITE?]`), and the model for every d ∈ ℂ,
  `DiracModelD.rules` (B14; 't Hooft–Veltman-style split via `γ₅`-conjugation; `[CITE?]`
  't Hooft–Veltman 1972). Code listing 3: the one-line definition of `contract_d`.
- `[DECISION: How much of the dim-reg construction to present — default chosen: one page plus an appendix; it is a self-contained contribution that may interest the Mathlib community independently.]`

### 4.3 Graphs and Feynman rules
- Custom half-edge graph type `FGraph` [G.10] (Mathlib `SimpleGraph` lacks multi-edges, legs,
  self-loops); cut graphs [G.17]; `IsDIS`/`IsPDF` [G.20]/[G.21] with `target_side` (Q-D1b),
  labelling factor 1/(nV!·nH!) (Q-D2), ghost cuts kept (Q6).
- Finiteness: [G.23] `finite_disGraphs`, [G.24] `finite_pdfGraphs` — proved (scan: clean).
- Feynman rules from the FeynRules SM model (Q4), Wilson-line rules derived from the same
  covariant-derivative sign (Q7); counterterm vertex rules (Q-H1, decided in PR #12).
- Light-front variables and the k⁻ integral by residues (`NOTES/design-lightfront.md`): [G.35b]
  `LF.integral_rational_eq_residue_sum` — proved (one scan hit is a name collision with
  `Polynomial.coeff`; verify with `#print axioms`); [G.31a] `cutMeasure := volume`.
- Graph values are **TODO-defs on main**: [G.34] `disGraphValue`, [G.35] `disIntegrand`, [G.36]
  `pdfGraphValue`, [G.37] `partonicDISValue`, [G.38] `partonicPDFValue`, [G.34a]
  `quarkSelfEnergy`.
- **In progress:**
  - PR #14 (Agent G): `GraphExpr` (factorized, pre-contraction integrand terms), `eval`/`evalD`,
    `MomentumRouting` (computable canonical routing, checked by `decide` on the handbag and real
    emission), G.34/G.35/G.36 bodies as `evalD`/`eval` of `disExpr`/`pdfExpr`; per-term
    evaluators GE.14/GE.15 still TODO-def; B15 (b′) Cauchy lemma LF.22–LF.26.
  - PR #15 (Agent N): UFO→Lean model layer (generator script, generated `Model/SM.lean` in
    progress), SU(3) colour algebra (Gell-Mann generators, C_F, C_A, structure-constant checks),
    fermion-chain/trace assembly.
  - PR #12 (Agent H): shared normalization helpers, G.34a body and closed form.
- Figure 4: the evaluation pipeline `CutGraph → GraphExpr → (eval: 4-d integrand | evalD:
  d-dim value)`, with approximators acting on `GraphExpr` (B18 S1).

### 4.4 Renormalization
- `MSbarScheme`, `Valid` (H2), `FiniteFor` (H1.fin); `msbarFactor` `S_ε = (4π)^ε/Γ(1−ε)` (Q8).
- Pole parts: [R.3] `exists_polePart`, [R.4] `IsPurePole.eq_of_sub_analyticAt` — proved; [R.16]
  zeros of `S_ε`, [R.17] `S_ε ≠ 0` near 0, [R.18] `Gamma_laurent_zero` — proved★ (R.18).
- Renormalized PDF `Z ⊗ f`: [R.13] `tendsto_pdfRenEps` — **sorry**; [R.14] `pdf_zero` —
  **sorry**; coupling re-expansion [H2.d5] `couplingPow` — **TODO-def** (Q16 option (A)).
- Coefficient-function space `CoeffFn`, `Regular` (Q15); Mellin convolution with plus
  prescription [R.8] `conv`.

### 4.5 Regions and approximators
- [RG.5] `IsRegion`, [RG.6] `Region`, order [RG.8] `R ≤ R'` iff `A(R') ⊆ A(R)` (Q12).
- Approximator [RG.11] `approx` and scale [RG.12] `regionScale` — **TODO-def**. Type change from
  `Integrand Γ →ₗ Integrand Γ` to `GraphExpr Γ →ₗ GraphExpr Γ` approved (B18 S1), to be made in
  PR #11 (Agent I, in progress; waits on PR #14). Abstract identities I.1–I.3 proved in PR #11.
- Worked examples: [RG.ex2] `realEmission_regions`, [RG.ex4] `exists_disGraph_without_topRegion`
  (cat's ears has no region) — proved.

### 4.6 Subtraction and assembly
- Abstract subtraction on a finite poset (Section 5.1), specialized to cut graphs in
  `Subtraction/Remainder.lean`.
- Assembly: [R.15] `F_eq_remainder_add_regionTerms` — **sorry** (restated after B12); [P4]
  `tendsto_sum_regionTermValue` — **sorry**; [P4.d1] `regionTermValue` — **TODO-def**; [A.1]
  `coeff` — **TODO-def**; [P5.1a] — proved (cond.).
- Code listing 4: the 5-line proof of P5.1a (it shows how the pieces fit:
  `remainder_bound` + R.15 + P4 + uniqueness of limits).

**Open items.** The graph-value layer (PRs #11, #12, #14, #15) determines whether Section 4.3 can
describe merged code. `[DECISION: Describe the GraphExpr design in the paper if PR #14 is still open at writing time — default chosen: yes, as "design and partial implementation (PR #14)", no claims of results.]`

---

## 5. What is proved

**Purpose.** State precisely what Lean has checked, with names, and give the counts.

### 5.1 The subtraction identity on an arbitrary finite poset (P2) — combinatorial core
- [P2.1] `Subtraction.subtractionTerm_eq` (recursion), [P2.2] `remainder_eq_local`, [P2.4]
  `subtractionTerm_eq_chainSum` (chain/forest expansion), [P2.5] `remainder_eq_prod_of_linear`
  (product form `∏(1 − T_R)` on a chain), [P2.6] `remainder_eq_zero_of_id` (exact approximators
  give zero remainder), [P2.7], [P2.9] — all **proved** (scan: clean).
- Claim: holds for any finite partial order and additive approximators; no chain assumption. This
  generality was needed because one-loop region posets are not chains (B7).

### 5.2 The remainder bound (P3) — the analytic step, from H4/H5
- **[P3.A]** `Subtraction.remainder_isBigO_abstract` — **proved★**: for any measure, integrand,
  finite poset of additive approximators, scale function and envelope, the pointwise collinear and
  hard bounds plus the integrated weight bound give `∫ remainder = O(g)`.
- [P3.A.1] `remainder_isBigO_of_weights` — proved (weight form).
- [P3] `remainder_bound`, [P3.e] `remainder_isBigO_of_graph` — **proved (cond.)**: the proof uses
  only P3.A, but the statement mentions TODO-defs (`disIntegrand`, `approx`, `regionScale`), so
  `#print axioms` shows `sorryAx` (`PROGRESS.md` header).
- Claim for the paper: "the mechanism of P3 is verified independently of the open conventions"
  (`NOTES/review-2026-12-02.md`, item 1). The review notes the argument does not use H5
  `integrable` nor `a_pos`/`b_pos`.
- Code listing 5: statement of `remainder_isBigO_abstract`.

### 5.3 Dimensional regularization and master integrals
- [P0] `radialDR`, `radialDimReg` (defs); [P0.3] agreement with the convergent integral; [P0.4]
  split-point independence; [P0.5] expansion independence; [P0.5l] linearity of the
  continuation; [P0.6]/[P0.7] analyticity, meromorphy; [P0c] `radialDR_scaleless`; [P0c.4]
  `WilsonAxioms.scaleless` (from the axioms alone); [P0.B3a] `scaleless_split_cancel` — proved.
- Master integrals: [P0.M1] massive tadpole, [P0.M3] massless tadpole = 0, [P0.M4–M6] Euclidean
  master formulas, [P0.FP.1] general Feynman parametrization, [P0.FP.6] two-point bubble at r = 0
  with massive lines, [P0.FP.E] products with complex masses — proved (scan: clean).
- Not proved: [P0.M2] `masslessBubble` — **sorry**; [P0b], [P0a.4] — **sorry**.
- Claim: "the Wilson axioms hold for the construction" is **not** yet a result.

### 5.4 One-loop partonic ingredients (in progress)
- Quark self-energy [G.34a]: closed form `ξ A(ε) Γ(ε) − ct`, `A(0) = −C_F`; `se_finite` for
  MS-bar δ₂; H2 + `se_finite` force `ct(ctQuark f 1) = δ₂` — **PR #12 (in progress)**.
- Scheme constants for the tuned subtractions (B12 option (iii)): μ_V² = μ_r² e² (vertex),
  μ_Σ² = μ_r² e⁻¹ (self-energy), and [G.35s.1] the tuned subtraction equals the MS-bar counterterm
  up to O(ε) — **PR #13 (in progress)**. Cross-checked by an exact d-dimensional Dirac-trace
  script (`scripts/b12_dtrace.py`, PR #13).
  `[DECISION: Present μ_V² = μ_r² e², μ_Σ² = μ_r² e⁻¹ as results only after PR #13 merges and the lead has checked them by hand — default chosen: yes.]`
- Textbook check (blueprint milestone 6: one-loop F₂ quark coefficient vs. textbook MS-bar) — not
  started on main; planned in PR #12's "Next".

### 5.5 Ward identities
- [P1a] `DiracTraceRules.ward_one_gluon` — proved (scan: clean; not in the axiom-checked list);
  [P1a.2] on-shell eikonal limit; [P1b] `ward_two_gluons_onShell` (abelian,
  two gluons) — proved.
- [W.1] `ct_ctCurrent_eq_ctQuark` (`Z₁^γ = Z₂` at one loop) — **proved (cond.)**: depends on
  [W.1b] `disSum_two_eq_wardPole` — **sorry** (needs G.34).
- The graph-level Ward identity P1 is **not stated** yet (needs G.35, RG.11).

### 5.6 Algebra and foundations
- Light-cone kinematics and Minkowski identities (F1.*); SU(N) Casimirs and generators for every
  N ≥ 2 (`SUNGenerators`, F1.C*); Dirac trace model at d = 4 and every d (F1.M.*); convolution
  algebra (`conv`) — proved/defs.
- SU(3)-specific identities (`T^aT^a = 4/3`, `f^{acd}f^{bcd} = 3δ^{ab}`, …) — **PR #15 (in
  progress)**.

### 5.7 Certificates of the fixes (Section 6 cross-reference)
- [H2.v3] old global pure-pole form forces numerators to vanish — proved★; [H2.v9] old form rejects
  `S_ε/ε` — proved★; [B12.v1] `B12Report.inv_junk` (junk integral is a real obstruction), [B12.v2]
  `B12Report.assemble` — proved.

**Figures/tables**
- Table 5.1: the headline proved results (ID, Lean name, one-line content, status, LOC).
- Fig. 5: status bar chart by module (from Table 4.1).

**Open items.** P0b/P0a.4/P0.M2 status at submission; which PRs have merged.

---

## 6. What formalization found

**Purpose.** For each defect found: the original statement, why it fails, the fix or decision,
and how Lean evidence certifies the fix. This is likely the most interesting section for
physicists. Source: `NOTES/blockers.md`, `NOTES/review-2026-12-02.md`, agent reports.

`[DECISION: Present all blockers or a selection — default chosen: a full table (6.0) plus 6–7 worked case studies in prose; minor/bookkeeping items only in the table.]`

### 6.0 Summary table

| ID | Original statement | Why it failed | Fix / decision | Status |
|---|---|---|---|---|
| B1 | H5 `integrable` on 4-d integrands incl. region terms | Collinear region terms contain UV-divergent k_T integrals at d = 4 (Collins §10.1.4 puts PDF renormalization inside the approximator) | One-loop "mixed formulation": H5 asks integrability only of integrand and remainder; region terms evaluated in dim reg with MS-bar PDF counterterms; all-order form → Q10 | decided (one loop) |
| B2 | Main theorem ∀ μ ∈ ℝ | μ ≤ 0 gives junk logs/limits | `0 < μr`, `0 < μf` (Q16) | resolved |
| B3 | Radial continuation from the joint convergence set | Not linear for r ≥ 1 (scaleless + massive summand) | Separate IR/UV continuation, split at every singular point | design amended; off critical path |
| B5 | Graph-level Ward identity ⇒ Wilson lines (P1) | Collins §11.3.2: non-zero leading-power remainder in non-abelian case | One loop: abelian-type suffices; all orders → Q18 (BRST vs. Labastida–Sterman) | open (all orders) |
| B6 | All-order theorems from one-loop H4/H5 | Hypotheses say nothing about k ≥ 3 | P5.1 is the target | open |
| B7 | "One top region, all others minimal" at one loop (RG.17) | False: cat's ears has no region; 4-leg target gives a diamond; single-scale H5 does not imply P3 | Multi-scale H4/H5; P2 on arbitrary posets; P3 proved | resolved |
| B8 | `DiracTraceRules` with two contraction fields | Cannot derive `γ^μ a̸ γ_μ = −(d−2)a̸` | Add d-dim contraction identities | resolved |
| B9 | H2 pure-pole clauses for all ε | Mathlib `Γ(−n) = 0` ⇒ `S_ε = 0` at ε = 1,2,…; forces all counterterms and Z⁽ʲ⁾ to 0; H2 unsatisfiable | Local form `IsPurePoleNear` | resolved; certified by H2.v3, v9, v10, v11 |
| B10 | H3 decay with some N > 0 | Tree-level PDF diverges for N ≤ 1; factorization false for N < 1; no per-leg support / conservation; one bad target falsifies H2 | Decay faster than any power, per-leg support, conservation; finiteness and H4/H5 per target | resolved; H3.1 witness |
| B11 | Main theorem over every functional obeying Wilson's axioms | Axioms don't constrain integrands with T.amp or Minkowski propagators: graph values undetermined | Use the construction `radialDimReg`; no Wick rotation; extend construction to DIS class | decided; work open |
| B12 | R.15 split for all Q, no integrability; MS-bar F vs. integrand-subtracted `disIntegrand` | Junk Lebesgue integrals; finite renormalization mismatch | Restated with H4/H5, `∀ᶠ Q`, `Tendsto`; tuned subtractions (option (iii)) | decided; constants in PR #13 |
| B13 | `accuracyWeight` at λ* = 0 | Lean `m/0 = 0` | Null-set lemma or explicit convention | open (minor) |
| B14 | Dirac model only at d = 4 | Possible inconsistency at non-integer d (vacuous) | `DiracModelD` for every d ∈ ℂ | resolved |
| B15 | Real-contour `disIntegrand` | Non-pinch ring zeros for timelike target legs ⇒ 1/t not L¹ ⇒ H4/H5 unsatisfiable; finite η fails (log(1/η)) | Contour deformation (b′), Cauchy lemma in PR #14 | decided, REVISIT |
| B16 | No current counterterm vertex | `FiniteFor` false at k = 2 with MS-bar `ctQuark` | `ctCurrent` vertex (F1); Ward lemma W.1 needs `se_finite` in H1 | decided; W.1 cond. |
| B17 | `i0` limit of E1 products | Mixed-sign real parts not covered | Phase T | parked |
| B18 | `approx` on traced scalar integrands | Approximator needs pre-contraction structure (example: f = a·h) | `GraphExpr` (S1) | decided; PRs #11, #14 |
| B19 | Real target: G.34/H5 per graph | Final-state singularity inside target-leg integral ⇒ plus distribution, H5 `integrable` fails per graph and per sum of cuts | Phase T; options (A)/(B)/(C) open | PR #13 (in progress) |

### 6.1 Case study: B9 — H2 forcing counterterms to vanish
- Original: `IsPurePole (fun ε => ct k ε / msbarFactor ε ^ j)` for all ε.
- Mechanism: a junk-value interaction (Mathlib's total `Γ` with `Γ(−n) = 0`) turns a textbook
  definition into a statement with infinitely many constraints; a polynomial in 1/ε with roots at
  every 1/n is zero.
- Consequence: H2 says "no counterterms"; with faithful graph values `pdf_finite` fails at k = 2;
  the main theorem would be vacuously true.
- Fix and certificates: [R.1a] `IsPurePoleNear`; [H2.v3], [H2.v9] (the old form is broken),
  [H2.v10], [H2.v11] (the new form admits `S_ε/ε`); [R.16]–[R.18].
- Lesson: non-vacuity lemmas for every hypothesis (`NOTES/review-2026-12-02.md`, item 3).

### 6.2 Case study: B10 — H3 decay too weak
- Original: decay `(1 + (|k⁻|P⁺ + k_T²)/m²)^{−N}` for some N > 0.
- Power count of the handbag: measure Λ⁴, integrand Λ^{−4N} ⇒ tree-level PDF finite only for N > 1;
  for N < 1 the 4-d handbag grows like Q^{2−2N}, so factorization is genuinely false for such
  targets.
- Structural lesson: a scheme hypothesis (H2) must not quantify over targets; one pathological
  target falsified it for everyone. Fix moved finiteness, H4, H5 to per-target hypotheses.
- Physics choice to flag for referees: decay faster than any power assigns perturbative power-law
  tails to graphs outside the blob (Q11, open for Soper).

### 6.3 Case study: B7 — one-loop region posets are not chains
- False lemma RG.17; counterexamples in Lean: [RG.ex4] `exists_disGraph_without_topRegion`
  (cat's ears), diamond poset for a 4-leg target (Agent D report).
- Agent C's counter-model: single-scale H5 does not imply P3 with two minimal regions.
- Fix: multi-scale H4/H5 (`NOTES/design-qd.md` appendix) + P2 on arbitrary finite posets + P3.A.

### 6.4 Case study: B11 — Wilson's axioms do not determine graph values
- The axioms fix the functional only on Gaussians and Euclidean propagator products; DIS integrands
  contain the target amplitude and Minkowski propagators with `i0`.
- Also exposed a contradiction between two design documents (Wick rotation or not).
- Decision: the theorem uses the construction; this turns "dim reg exists" from a hypothesis into
  a definition plus proof obligations (P0b, P0a.4, extension to the DIS class).

### 6.5 Case study: B12 (+ B16) — R.15 false as stated, and a missing counterterm
- Junk integral: Lebesgue integral of a non-integrable function is 0 in Lean; certified by
  [B12.v1] `B12Report.inv_junk`.
- Scheme mismatch: MS-bar in `F` vs. integrand-level subtraction in `disIntegrand` differ by a
  finite renormalization times lower-order graphs.
- B16 (found while fixing B12): no counterterm vertex for the EM current ⇒ the k = 2 DIS sum keeps
  a pole `2C_F S_ε H/ε`. Lead's note: in a massless on-shell calculation this is bookkeeping, not
  physics (vertex UV pole cancels scaleless leg self-energies). Fix F1 (`ctCurrent`), plus
  `se_finite` in H1 so that W.1 (`Z₁^γ = Z₂`) is derivable; Agent M showed one-loop finiteness
  alone pins only `2(c_γ − c) = c − δ₂ᵗ`.
- Restated R.15 and the reduction lemma P5.1a.

### 6.6 Case study: B15 — ring zeros and contour deformation
- Phase C clean; real targets with timelike legs produce non-pinch zeros; the H3.1 witness
  `gaussTarget` is such a target, so on the real contour H4/H5 would be unsatisfiable for the
  very witness that shows H3 is non-vacuous.
- Why finite `i0 = η` with uniform bounds fails: `∫|g|/|t − iη| ≈ 2|g| log(1/η)`.
- Decision (b′): Collins-style contour deformation inside `disIntegrand`; H3–H5 and the main
  theorems unchanged; Cauchy lemma (rectangle detour) LF.22–LF.26 in PR #14 (in progress). Marked
  REVISIT.

### 6.7 Case study: B19 — H5 `integrable` fails per graph for real targets
- Final-state singularity K² → 0 is interior to the target-leg integral; Born/virtual on δ(K²),
  real emission ~ (K²)^{−1−ε}; their sum is a plus distribution in the target-leg variable, not a
  function. H5 `integrable` fails per graph and per sum of cuts.
- Status: found in PR #13 (in progress); moved to phase T; options (A) Hölder regularity in H3 +
  final-state mapping, (B) uncut forward amplitude with deformed contour, (C) defer.
- Message: the one-loop theorem currently has content only for targets for which H4/H5 can hold;
  phase C (partonic) is unaffected. Ties to the non-vacuity gap in Section 3.3.

### 6.8 Smaller findings worth a paragraph
- B13 junk value at λ* = 0; B14 consistency of d-dimensional Dirac rules; B18 (the type of an
  approximator must see pre-contraction structure; minimal example `f = a·h`); B3 (linearity
  failure of a natural continuation; Agent F's translated-propagator counterexample).
- Correction recorded in `docs/paper-notes/scheme-conversion.md`: an earlier claim that the two
  MS-bar factors give different C⁽ʲ⁾ for j ≥ 2 was wrong.

**Figures/tables**
- Table 6.0 (above).
- Fig. 6: "taxonomy of defects": junk values (B2, B9, B12.1, B13), too-weak hypotheses (B10,
  B6), too-strong / unsatisfiable hypotheses (B1, B15, B19), wrong combinatorial claims (B7),
  under-determined definitions (B11, B18), missing physics ingredient (B16).
  `[DECISION: Use this taxonomy as the organizing frame of Section 6 — default chosen: yes, it reads better for physicists than blocker numbers.]`
- Timeline figure: when each blocker was found and resolved (2026-12-02/03), from git history.

**Open items.** B15 REVISIT and B19 options; final status of B12 constants (PR #13); B13.

---

## 7. Conventions and scheme conversion

**Purpose.** Record the convention decisions that fix the statement's meaning, and summarize
`docs/paper-notes/scheme-conversion.md` (reuse; don't duplicate).

**Key claims**
- Table 7.1, conventions with decision IDs: Q0 (complex d), Q1 (metric, light cone), Q2 (Dirac,
  no γ₅), Q3 (order = a_s(μ_r)^n; bare coupling with S_ε), Q4 (FeynRules SM; vertex factors), Q5
  (Feynman gauge first), Q6 (ghost cuts kept), Q7 (Wilson lines, eikonal rules, PDF operator
  normalization, CDR, polarization averaging), Q8 (Collins's S_ε), Q9 (frame, projectors), Q15
  (CoeffFn space), Q16 (theorem shape), Q17 (target indices), Q-D1…D6, Q-G1/G2, Q-M1–M3, Q-B15,
  Q-H1/H2 (PR #12).
- From `scheme-conversion.md` (claims **not formalized**; candidate lemmas
  `msbarFactor_ratio`, `scheme_independence` in its §4):
  - converting the expansion parameter (table);
  - Collins's S_ε vs. `(4π e^{−γ_E})^ε`: identical renormalized results at ε = 0 to all orders
    (ratio 1 + O(ε²) = ε-dependent scale shift);
  - MS vs. MS-bar: scale shift survives, `μ²_MS = μ²_MS-bar e^{γ_E}/(4π)`;
  - general rule for r(ε) with r(0) = 1.
- β-function coefficients quoted there: mark `[CHECK]` against a standard reference before
  publication.

**Lean evidence.** `msbarFactor` [R.2] (def); [W.0] `tendsto_msbarFactor_zero` (proved); scheme
independence — not formalized.

**Open items.** `[DECISION: Formalize `msbarFactor_ratio` / `scheme_independence` before the paper, or present §3 of scheme-conversion.md as an informal remark — default chosen: informal remark, flagged as not formalized.]`

---

## 8. Methodology

**Purpose.** Describe factually how the work was done: one blueprint as source of truth, explicit
hypotheses as structures, no axioms, multi-agent AI-assisted development, PR review by the domain
expert. No marketing; only what git history and PRs show.

**Key claims (each checkable in the repo)**
- Single specification `docs/blueprint.md`; working rules in `CLAUDE.md` (never change H1–H5 or
  the main theorem without approval; never weaken a statement to get a proof through; record
  falsity in `NOTES/blockers.md`; three failed approaches ⇒ record and move on; never invent
  Mathlib lemma names).
- No `axiom`, `admit`, `native_decide`, `implemented_by` (verified by review 2026-12-02;
  `scripts/check_axioms.lean`).
- Traceability: blueprint IDs in docstrings → generated `PROGRESS.md`.
- Timeline: initial commit 2026-12-02 00:04 (−05:00); statements for all chapters ("Phase 1")
  within the first hour; 124 commits on `main` and 10 merged PRs (#1–#10) by 2026-12-03; 5 draft
  PRs open (#11–#15). Commits are authored by the project lead and by "Claude".
- Agents: work reports A–F (`NOTES/agent-*.md`, wave 1), then agents G, H, I, J2, K, L, M, N
  (reports and PRs). Each agent worked on a branch and opened a PR listing blueprint IDs, changed
  statements (old → new, with the approving decision) and items needing the lead.
- Review: a read-only review (`NOTES/review-2026-12-02.md`) found B9–B14; the lead decided every
  statement change; decisions are dated in `NOTES/questions.md` and `NOTES/blockers.md`.
- Builds: memory-capped local builds and a SLURM interface to the ICER cluster; GitHub CI builds
  every PR.
- Statistic to include: of N statement changes, how many were triggered by a falsity/vacuity
  finding, and who found them (review, agent, lead). `[TODO: compute from blockers.md]`
- What the workflow did **not** do: no agent changed an approved statement without a recorded
  decision (check: every "old → new" in PR bodies cites a decision); physics conventions were
  decided by the lead (Q*), not by agents.
- Limitations of the method to state: speed (two days) means the statements have not yet had
  external expert review (Soper sign-off pending); some "proved" labels rest on per-declaration
  `sorry` checks, not a global axiom sweep.

`[DECISION: Level of detail about AI agents (model names, number of sessions, cost) — default chosen: describe roles and process only; no model names or costs unless the lead wants them; follow the venue's AI-disclosure policy.]`
`[DECISION: Authorship and credit for agent-produced work — default chosen: lead as author; AI assistance disclosed in methods/acknowledgements per venue policy.]`

**Figures/tables**
- Fig. 7: workflow diagram (blueprint → agent branch → PR with ID table → lead review → merge →
  PROGRESS regeneration), with the blockers/questions files as side channels.
- Table 8.1: agents, their scope, and PRs (from PR titles: #1–#15).

**Open items.** Compute the statistics; confirm the lead's preferred framing.

---

## 9. Limitations and roadmap

**Purpose.** Say clearly what is not done and what it would take.

**Key claims**
- **One loop first.** P5.1 remaining work: graph values (PRs #12, #14, #15), approximators (PR
  #11), scheme lemma `∑_Γ (disGraphValue − DR[disIntegrand]) → 0`, R.15, W.1b, R.13/R.14, P4,
  `coeff`, `coeff_regular`, `couplingPow`, the H4/H5 witness (Section 3.3).
- **Phase C vs. phase T.** Phase C (on-shell collinear partonic legs, r = 0) is clean (B15
  analysis). Real targets (phase T) carry B15 (REVISIT), B17 (mixed-sign `i0` limits), B19
  (final-state singularity in target-leg integral), B12.5 (cut-line convention), B3 (r ≥ 1).
- **All orders.** P5.F and P5 need all-order H4/H5 (Q10, Q14; B1, B6) and a non-abelian K-gluon
  route (B5, Q18: BRST vs. Labastida–Sterman). All-order H2 = BPHZ, not planned.
- **General gauge** (Q5): `th.gaugeParam` stays a parameter; the ξ-dependence of G.34a is handled
  by an exact identity in PR #12.
- **Generalizations listed in the repo:** SU(N_c) (Q17), target legs in d dimensions, physical
  polarization sum without ghost cuts (Q6 follow-up), massive quarks.
- **Hypothesis-reduction roadmap** (`NOTES/design-hypotheses-roadmap.md`): after P5.1, prove P0b,
  compute one-loop H2, prove H4/H5 graph by graph at one loop, so that the one-loop theorem rests
  only on H3.
- Out of scope (blueprint table): polarized DIS, SIDIS, Drell–Yan, higher twist, resummation,
  heavy-quark schemes.

**Figures/tables**
- Table 9.1: roadmap with dependencies and the blockers each step must clear.

**Open items.** `[DECISION: Whether the paper waits for P5.1 or goes out as a "status + findings" paper — default chosen: write it so it can go out either way; the findings (Section 6) and the proved core (Section 5) stand without P5.1.]`

---

## 10. Related work

**Purpose.** Place DISFact among formalizations of physics/analysis and in the factorization
literature. All entries are `[CITE?]` until checked; no page/equation numbers are invented.

### 10.1 Formalized physics and analysis
- HepLean / PhysLean (Lean 4 library for high-energy physics; J. Tooby-Smith),
  arXiv:2405.08863 — existence confirmed by web search in this session. Related: index notation
  in Lean 4 (arXiv:2411.07667) and Wick's theorem in PhysLean (arXiv:2505.07939) — confirmed to
  exist; check authorship and venues. The blueprint already notes PhysLean's Feynman-diagram
  structures as possibly reusable. `[CITE?]`
- Formalizations of special relativity / spacetime in Isabelle (e.g. axiomatic relativity work)
  `[CITE?]`.
- Real/complex analysis libraries: Mathlib (cited in README), Coquelicot (Coq), Isabelle/HOL
  analysis `[CITE?]`.
- Large Lean projects using a blueprint workflow (leanblueprint; e.g. the Liquid Tensor
  Experiment, PFR, Fermat's Last Theorem project) `[CITE?]` — relevant to Section 8.
- Computer-algebra verification of perturbative calculations (FeynCalc, FORM) as the
  non-formal baseline; PR #15 mentions FeynCalc normalization checks `[CITE?]`.
- AI-assisted theorem proving / autoformalization `[CITE?]` — only if the venue expects it;
  keep factual.

### 10.2 Factorization and the inputs to the hypotheses (all named in the repo)
- J. C. Collins, *Foundations of Perturbative QCD*, CUP (2011) — primary source. Section
  references used in the repo (§§3.2, 8.3.1, 10.1.2–10.1.4, 10.7, 11.3.1–11.3.2, 11.9) must be
  re-checked against the book before citing; p. 317 and pp. 407–408 are quoted in
  `NOTES/blockers.md` B1, B5 from `refs/collins-foundations-pqcd.pdf`.
- J. C. Collins, D. E. Soper, G. Sterman, "Factorization of Hard Processes in QCD", Adv. Ser.
  Direct. High Energy Phys. 5 (1989) 1, arXiv:hep-ph/0409313 (in README).
- Libby–Sterman 1978 (power counting) `[CITE?]`; Labastida–Sterman 1985 (diagrammatic Ward
  identities) `[CITE?]`; Grammer–Yennie (K-gluon) `[CITE?]`; Jaffe 1983 (support of parton
  distributions) `[CITE?]`; Wilson 1973 (dim reg axioms) `[CITE?]`; Collins, *Renormalization*
  (1984) `[CITE?]`; BPHZ/Zimmermann `[CITE?]`; 't Hooft–Veltman 1972 `[CITE?]`; Peskin–Schroeder
  App. A `[CITE?]`; Gel'fand–Shilov (distributions `(x − i0)^λ`) `[CITE?]`; Joglekar–Lee
  (operator classification) `[CITE?]`.
- "Collins and Rogers (2008)" as cited by Collins §11.3.2 for the non-zero K-gluon remainder:
  the exact reference must be taken from Collins's bibliography. A web search found Collins–Rogers,
  Phys. Rev. D 87 (2013) 034018 (arXiv:1210.2100), which is a **different** paper (TMD definitions);
  do not cite it for this point. `[CITE?]`
- OPE route to DIS moments (blueprint open question "Regions or OPE?") `[CITE?]`.
- The lead's thesis (appendix used for `couplingPow`): https://d.lib.msu.edu/etd/6889 (in repo).

**Open items.** Verify every `[CITE?]` against the source; decide how much formal-methods
literature to include (depends on venue).

---

## 11. Claims audit

Each headline claim → Lean evidence → status. **⚠** marks a claim that depends on a `sorry` or a
TODO-def; such claims must be worded as "stated", "reduced to", or "in progress".

| # | Headline claim | Lean evidence | Status | Flag |
|---|---|---|---|---|
| 1 | Leading-twist factorization of inclusive DIS holds, conditional on H1–H5 | [P5] `dis_factorization` | sorry; blocked (B6) | ⚠ not proved |
| 2 | One-loop factorization (Feynman gauge) | [P5.1] `dis_factorization_oneLoop` | sorry | ⚠ not proved |
| 3 | P5.1 follows from R.15, P4 and P3 (per instance) | [P5.1a] `oneLoop_bound_of_R15_P4_P3` | proved (cond.) | ⚠ uses R.15, P4 (sorry), TODO-defs |
| 4 | Subtraction identity on any finite region poset | [P2.1], [P2.2], [P2.4]–[P2.7], [P2.9] | proved (scan) | verify axioms |
| 5 | Remainder is power suppressed given H4/H5 (abstract) | [P3.A] `remainder_isBigO_abstract` | proved★ | — |
| 6 | Remainder bound for DIS cut graphs | [P3] `remainder_bound`, [P3.e] | proved (cond.) | ⚠ statement uses TODO-defs `disIntegrand`, `approx`, `regionScale` |
| 7 | Dim reg is constructed (radial continuation), linear, meromorphic, split-independent | [P0], [P0.3]–[P0.7], [P0.5l] | proved (scan) | verify axioms |
| 8 | Dim reg construction satisfies Wilson's axioms | [P0b] `radialDimReg_wilsonAxioms` | sorry | ⚠ |
| 9 | Agrees with Lebesgue at integer dimension | [P0a.4] `radialDimReg_eq_lebesgue` (general); [P0.3], [P0.E2.b6] (special cases) | sorry (general); proved (special) | ⚠ word carefully |
| 10 | Scaleless integrals vanish | [P0c] `radialDR_scaleless`, [P0c.4], [P0.B3a] | proved (scan) | — |
| 11 | One-loop master integrals (tadpoles, Euclidean formulas, Feynman parametrization, massive bubble, complex masses and `i0` limits) | [P0.M1], [P0.M3]–[P0.M6], [P0.FP.1], [P0.FP.6], [P0.FP.E], [P0.FP.E18] | proved (scan) | — |
| 12 | Massless bubble | [P0.M2] `masslessBubble` | sorry | ⚠ |
| 13 | d-dimensional Dirac rules are consistent for every d ∈ ℂ | [F1.M.5] `DiracModelD.rules`, `diracTraceRules_exists` | def / proved (scan) | — |
| 14 | H3 is not vacuous | [H3.1] `exists_collinearScaling_nontrivial` | proved★ | — |
| 15 | H2 is not vacuous (admits non-zero counterterms) | [H2.v10], [H2.v11] | proved★ | — |
| 16 | The original H2 was vacuous | [H2.v3], [H2.v9] | proved★ | — |
| 17 | H4/H5 (and `FiniteFor`) are satisfiable | — | **not stated** | ⚠ gap; theorem could be vacuous |
| 18 | Finitely many DIS/PDF cut graphs per order | [G.23], [G.24] | proved (scan) | — |
| 19 | One-loop region posets need not be chains; some graphs have no region | [RG.ex4], [RG.ex2] | proved (scan) | — |
| 20 | One-gluon eikonal identity; two-gluon abelian identity | [P1a], [P1a.2], [P1b] | proved (scan) | — |
| 21 | Graph-level Ward identity (P1) | — | not stated | ⚠ |
| 22 | One-loop `Z₁^γ = Z₂` | [W.1] `ct_ctCurrent_eq_ctQuark` | proved (cond.) | ⚠ uses [W.1b] (sorry, needs G.34) |
| 23 | Renormalized PDFs have the form `Z ⊗ f`; tree PDF | [R.13], [R.14] | sorry | ⚠ |
| 24 | Pole parts exist and are unique; Laurent expansion of Γ at 0 | [R.3], [R.4], [R.18] | proved / proved★ (R.18) | — |
| 25 | Coefficient functions are regular distributions | [A.3] `coeff_regular` on [A.1] `coeff` | sorry on TODO-def | ⚠ |
| 26 | Quark self-energy closed form; MS-bar δ₂ forced by H2 + finiteness | G.34a.1–5 | PR #12 (in progress) | ⚠ not on main |
| 27 | Tuned-subtraction scheme constants μ_V² = μ_r² e², μ_Σ² = μ_r² e⁻¹ | G.35s.1–4 | PR #13 (in progress) | ⚠ not on main |
| 28 | Contour deformation equals the `i0` limit (Cauchy, rectangle detour) | LF.22–LF.26 | PR #14 (in progress) | ⚠ not on main |
| 29 | SU(3) colour identities | F2.4–F2.12 | PR #15 (in progress) | ⚠ not on main (SU(N) Casimirs on main: proved) |
| 30 | Collins's S_ε and `(4πe^{−γ_E})^ε` give identical renormalized results | — (`scheme-conversion.md` §3) | not formalized | ⚠ informal |
| 31 | No `axiom`/`admit`/`native_decide`/`implemented_by` anywhere | review 2026-12-02; `scripts/check_axioms.lean` | checked (grep) | re-check at freeze |
| 32 | ~500 lemmas proved | `PROGRESS.md` counts | count of sorry-free bodies | ⚠ includes cond. results; say so |

---

## Appendix A. Material to collect before writing

- Regenerate `PROGRESS.md` and the counts at the freeze commit.
- `#print axioms` on every declaration in the claims audit (replace "proved (scan)").
- Verbatim Lean listings: `dis_factorization_oneLoop`, `ApproximatorBounds`,
  `remainder_isBigO_abstract`, `DiracModelD.contract`, `IsPurePoleNear`, the P5.1a proof.
- Git-history statistics for Section 8.
- Final status of PRs #11–#15.

## Appendix B. Verification notes from drafting this outline

- No Lean toolchain was available in the drafting session; no Lean was compiled.
- "proved (scan)" comes from a grep-based transitive dependency scan over `DISFact/` source text
  (unique declaration names, comments stripped). Known false positive: `LF.integral_rational_eq_residue_sum`
  flagged through a name collision with `coeff`. The scan confirmed that `remainder_bound`,
  `ct_ctCurrent_eq_ctQuark` and `oneLoop_bound_of_R15_P4_P3` depend on `sorry`/TODO-defs, in
  agreement with `PROGRESS.md`.
- Collins section/page numbers are quoted from the repo's notes, not checked against the book in
  this session.
