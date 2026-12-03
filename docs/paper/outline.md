# DISFact paper: outline (draft v1)

Basis: `main` at `0c64e09` (2026-12-03). Open draft PRs #11–#15 are described as **in progress**.
No Lean was built for this outline.

## How to read the status labels

| Label | Meaning |
|---|---|
| **proved✓** | `PROGRESS.md` says proved, and the repo records a clean `#print axioms` for it (`PROGRESS.md` header, `scripts/check_axioms.lean`) |
| **proved** | `PROGRESS.md` says proved; no `sorry` dependency found by reading/grep, **not machine-checked here** |
| **proved†** | proof body has no `sorry`, but the result or its statement depends on a `sorry` or TODO-def |
| **sorry** | stated, proof missing |
| **TODO-def** | definition with a `sorry` body |
| **PR #n** | only on an open draft PR; not part of `main` |

`PROGRESS.md` marks a row "proved" from its own body, so †-cases appear there as "proved".

## Read first: points that change what the paper can claim

1. **The main theorem is not proved**, at any order. P5.1, P5.F and P5 are all `sorry`.
2. **Satisfiability of H4/H5 is not established for any nonzero target.** B15 (ring zeros) and
   B19 (PR #13: H5 `integrable` fails for real targets) both bear on it. See §3.5 and D1.
3. **P0b is false for the current `radialDimReg`** at r ≥ 1 parallel dimensions (B3). The main
   theorems use that construction. Repair is decided and scheduled, not done.
4. **Several statements have no fixed meaning yet**: 11 TODO-defs on `main`.

---

## Title candidates
1. *Machine-checking collinear factorization: a conditional formalization of deep-inelastic scattering in Lean 4*
2. *What does a factorization proof assume? Formalizing leading-twist DIS in Lean*
3. *Hypotheses made explicit: the Collins–Soper–Sterman subtraction argument in Lean 4*
4. *Toward a verified factorization theorem for inclusive DIS*
5. *Holes found by a proof assistant: lessons from formalizing QCD factorization*

`[DECISION D2: paper scope — default chosen: status/methods paper ("framework, verified core,
what formalization found"), submitted before P5.1 is proved; titles 2 or 3.]`

## Draft abstract
We describe DISFact, an ongoing formalization in Lean 4 and Mathlib of leading-twist collinear
factorization for inclusive deep-inelastic scattering, following the subtraction method of
Collins, Soper and Sterman. The analytic physics input is not proved: it is stated as explicit
hypotheses on the renormalization scheme and on each target, passed to the theorem as ordinary
Lean structures. The main theorem and its one-loop milestone are stated but not yet proved.
Proved so far are the subtraction identity on an arbitrary finite poset of regions, an abstract
remainder bound under pointwise accuracy and power-counting assumptions, a radial construction of
dimensional regularization for the integrals treated so far, and supporting color, Dirac and
light-cone algebra. Writing the statements precisely exposed defects that had passed as
reasonable, including a renormalization hypothesis that forced all counterterms to vanish and a
missing electromagnetic-current counterterm. We report these defects, their resolutions, and the
questions that remain open.

## Target venue
`[DECISION D3: venue — default chosen: a physics journal open to methods papers (JHEP or SciPost
Physics), with an arXiv hep-ph primary and cs.LO cross-list.]`

| Option | Fits if the emphasis is | Cost |
|---|---|---|
| JHEP / PRD / SciPost Physics | factorization physics and §6 | Lean detail must be light |
| Computer Physics Communications | the software artifact | expects a usable, stable library |
| ITP / CPP; J. Automated Reasoning | formalization technique | physics compressed; likely wants a finished theorem |

`[DECISION D4: authorship, and how AI assistance is disclosed — default chosen: human authors
only, with a methods section and an explicit disclosure statement per venue policy.]`

---

## 1. Introduction
**Purpose.** Say why a factorization proof is worth formalizing and what a conditional theorem
delivers.

Claims:
- Factorization proofs combine combinatorics/algebra with analytic estimates; the paper checks the
  former and names the latter (blueprint "Purpose and scope").
- A conditional theorem makes the assumption list auditable by a physicist. It does not show the
  assumptions are true, or even satisfiable. State both halves.
- Hypotheses are `structure`s, not `axiom`s, so they cannot introduce an inconsistency into Lean.
  (An unsatisfiable hypothesis still makes the theorem vacuous: B9, B10.)
- Why DIS first: one hadron, no measured final-state hadrons, no Glauber problem (blueprint).
- Contributions to list: (i) formal statement; (ii) verified core; (iii) catalogue of defects
  found (§6); (iv) a described workflow (§8).

Lean evidence: none beyond later sections.

Figure/table:
- **Fig. 1**: schematic "proved / assumed / open" map of the factorization argument.

Open items: D2.

## 2. Physics background
**Purpose.** Fix notation and split the textbook argument into combinatorial and analytic parts.

### 2.1 Kinematics and observables
- e + h → e + X, one-photon exchange, unpolarized, massless quarks (blueprint scope).
- Exact Nachtmann kinematics, standard W^{μν} decomposition, d-dimensional projectors (Q9).
- Metric and light-cone conventions (Q1). Structure functions F1, F2.

### 2.2 Parton densities
- Light-cone operator definition with future-pointing Wilson line; normalization of Q7.
- MS-bar renormalization at μ_f, expanded in α_s(μ_r) (Q16).

### 2.3 The subtraction argument (Collins chs. 8, 10, 11)
- Regions of cut graphs; approximators T_R; C_R Γ = T_R(Γ − Σ_{R'<R} C_{R'} Γ); remainder;
  Ward identities; assembly into C ⊗ f.

| Ingredient | Kind | In DISFact |
|---|---|---|
| Leading regions, power counting | analytic | assumed (H4) |
| Approximator accuracy | analytic | assumed (H5) |
| Target behaviour | analytic / modelling | assumed (H3) |
| UV renormalization to all orders | analytic + combinatorial | assumed (H2, finiteness) |
| Subtraction identity | combinatorial | proved (P2) |
| Remainder bound from the above | analytic, elementary | proved abstractly (P3.A) |
| Ward identities | algebraic | partial: line identities only |
| Assembly into C ⊗ f | algebraic + limits | sorry (R.15, P4) |

Figures:
- **Fig. 2**: DIS cut diagram with target subgraph T and hard part.
- **Fig. 3**: handbag and one-loop real-emission graph with their regions (matches
  `Regions/Examples.lean`).

Open items: none blocking. `[DECISION D5: how much textbook background — default chosen: two
pages, pointing to Collins.]`

## 3. The formal statement
**Purpose.** Show exactly what is claimed, hypothesis by hypothesis.

### 3.1 Theorems

| ID | Lean name | Scope | Status |
|---|---|---|---|
| **[P5.1]** | `dis_factorization_oneLoop` | g_s powers k ≤ 2, Feynman gauge | sorry (current target) |
| **[P5.F]** | `dis_factorization_feynmanGauge` | all orders, Feynman gauge | sorry (B1, B5, B6) |
| **[P5]** | `dis_factorization` | all orders, general ξ | sorry (B6) |

**Listing 1**: the conclusion of `dis_factorization_oneLoop` from `DISFact/Main.lean`:

```lean
∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
(∀ j i a rr rf, (C j i a rr rf).Regular) ∧
∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
  (hfin : ren.FiniteFor T)
  (hLR : LeadingRegions.InclusiveDIS ren T)
  (hPC : ApproximatorBounds ren T hLR),
∀ (k : ℕ) (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr)
  (hμf : 0 < μf),
∃ (p : ℝ) (_ : 0 < p) (N : ℕ), (fun Q => F ... - ∑ j, ∑ a, conv (C j i a ..) (pdf ..) x)
    =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N)
```
(abbreviated with `...`; print the full statement in an appendix).

Points to make:
- `∃ C, ∀ T` is universality (blueprint; `Main.lean`).
- Orders count powers of g_s/(4π); odd k allowed; C^{(j)} indexed by a_s (Q-D6).
- The bound is for fixed x, μ_r, μ_f as Q → ∞, with some p > 0 and N that are not specified.
  No uniformity in x. The informal "p = 2 at twist four" is **not** in the Lean statement.
  `[DECISION D6: discuss fixed μ as Q → ∞ (C is then evaluated at μ/Q → 0) — default chosen:
  state it plainly as the formal statement's form and note the log^N allowance.]`
- `CoeffFn.Regular` (Q15) keeps `conv` from returning a junk value.
- `F` **[R.12]** and `pdf` **[R.11]** are `limUnder` limits; `FiniteFor` supplies existence.

### 3.2 Hypotheses, informal beside formal

| Hyp. | Informal | Lean | Status of the definition |
|---|---|---|---|
| H1 | dim reg exists; renormalized sums finite | `radialDimReg` **[P0]** (constructed); `MSbarScheme.FiniteFor` **[H1.fin]** (assumed per target; includes `se_finite`) | def; depends on TODO-defs |
| H2 | MS-bar counterterms and PDF kernel are S_ε^j × pure pole | `MSbarScheme` **[H2.d1]**, `.Valid` **[H2]** | def |
| H3 | support, per-leg support, momentum conservation, decay faster than any power | `TargetSubgraph.CollinearScaling` **[H3]** | def (docstring still says DRAFT) |
| H4 | envelope whose accuracy-weighted integral is power suppressed | `LeadingRegions.InclusiveDIS` **[H4]** | def over TODO-defs |
| H5 | integrability; pointwise (λ*/Q)^a and (m/λ*)^b bounds | `ApproximatorBounds` **[H5]** | def over TODO-defs |

- **Listing 2**: `CollinearScaling` and `ApproximatorBounds` verbatim.
- H1 is no longer an abstract hypothesis: Wilson's axioms became a theorem to prove, P0b (B11).
- H3, H4, H5, finiteness are **per target** (B10 decisions). H4/H5 are stated for k ≤ 2 only.
- H5 is multi-scale: λ* = min over non-maximal regions (B7, Q-RG17).

### 3.3 Are these the standard inputs? (argument to make, with limits)
- Map each to its source as in the blueprint table: Wilson 1973; Collins; Libby–Sterman;
  Collins §§10.1, 10.7.
- Say where the formalization departs: H3 decay is stronger than perturbative tails allow, which
  assigns those tails to explicit graphs (Q11, open for Soper); H4/H5 are provisional one-loop
  forms (Q12–Q14).
- `[DECISION D7: may the paper say "exactly the standard inputs"? — default chosen: no; say
  "intended to encode the standard inputs; under expert review".]`

### 3.4 Non-vacuity evidence that exists

| What is shown | Lean | Status |
|---|---|---|
| H3 has a nonzero witness | `exists_collinearScaling_nontrivial` **[H3.1]**, witness `gaussTarget` | proved✓ |
| H2 pole clauses admit nonzero counterterms | `isPurePoleNear_div_msbarFactor_pow` **[H2.v10]**, `isPurePoleNear_msbarFactor_mul_inv_div` **[H2.v11]** | proved✓ |
| Dirac trace rules have a model at every d | `diracTraceRules_exists` **[F1.M.6]** | proved |
| DIS graph sets and regions are non-empty | `handbag_mem_disGraphs` **[G.43d]**, `realEmission_regions` **[RG.ex2]** | proved |

- H2.v10/v11 cover the pole-form clauses only, not all of `Valid` together with finiteness.

### 3.5 What is **not** shown (must appear in the paper)
- No model of `MSbarScheme.Valid` + `FiniteFor` for a nonzero target (needs graph values).
- No model of H4/H5 for any nonzero target.
- B15: on a real contour, H4/H5 are unsatisfiable for targets nonzero on timelike legs,
  including `gaussTarget`. Decided fix: contour deformation, **not yet implemented**, marked
  REVISIT.
- B19 (**PR #13**, in progress): for real targets, final-state singularities make H5 `integrable`
  fail per graph and per sum of cuts at fixed light-front variables. Moved to phase T.
- P5.1 quantifies over `TargetSubgraph`s, while the phase-C calculations use partonic values
  (G.37, G.38). The lead should say how these fit together.
- `[DECISION D1: how to present vacuity risk, and whether to hold submission until a nonzero
  target satisfying H3–H5 exists — default chosen: state the risk in §1, §3 and §9; claim no
  non-vacuity beyond the table in §3.4.]`

Open items: B1, B3, B4, B13, B15, B19 (PR #13); all TODO-defs.

## 4. Formalization architecture
**Purpose.** Explain how the physics objects are represented and which choices mattered.

### 4.1 Module layout
**Table/Fig. 4**: `Foundations → DimReg → Graphs → Regions / Renorm → Subtraction, Ward →
Assembly → Main`. Check arrows against actual imports before drawing.
- Docstrings carry blueprint IDs; `PROGRESS.md` is generated from them
  (`scripts/progress_table.py`).
- Blueprint design choices: scalar integrands early; series as sequences with Cauchy products;
  custom half-edge graph type; d : ℂ (Q0).
- "Scalar integrands early" later failed for approximators (B18, §6).
- The blueprint mentions a `leanblueprint` LaTeX source; none is in the repo. Do not claim one.

### 4.2 Dimensional regularization
Claims and evidence:

| Claim | Declaration | Status |
|---|---|---|
| Wilson axioms stated as a structure | `DimReg.WilsonAxioms` **[H1]** | def |
| Radial continuation, IR and UV | `DR.radialDR` **[P0]**, `analyticAt_radialDR` **[P0.6]**, `meromorphicOn_radialDR` **[P0.7]** | def / proved |
| Independent of split point | `DR.radialDR_indep_split` **[P0.4]** | proved |
| Agrees with the convergent integral | `DR.radialDR_eq_radialIntegral` **[P0.3]** | proved |
| Propagator closed form | `DR.radialDR_propagator` **[P0.13]** | proved |
| Scaleless power integrals vanish | `DR.radialDR_scaleless` **[P0c]** | proved |
| Scaleless vanish from axioms alone | `DimReg.WilsonAxioms.scaleless` **[P0c.4]** | proved (conditional on axioms) |
| Complex masses and i0 limits | `DR.radialDR_propagatorC` **[P0.E1.10]**, `DR.tendsto_tadpoleC_boundary` **[P0.E1.13]** | proved |
| Feynman parameters, products at r = 0 | `DR.integral_feynIntegrand` **[P0.FP.1]**, `DR.radialDimReg_radialProduct` **[P0.FP.3]** | proved |
| ε-continued endpoint integrals | `DR.endpointDR` **[P0.E2.d9]**, `DR.endpointDR_betaModel` **[P0.E2.m]** | def / proved |
| Construction obeys Wilson's axioms | `radialDimReg_wilsonAxioms` **[P0b]** | sorry; **false as defined** (B3) |
| Agreement with Lebesgue at integer d | `radialDimReg_eq_lebesgue` **[P0a.4]** | sorry |

- No Wick rotation; only transverse directions continued; k⁺, k⁻ ordinary (B11).
- Target-leg integrals are not continued (lead, 2026-12-02); B19 puts pressure on this.
- **Listing 3**: the B3 counterexample in words (scaleless + massive summand, empty strip).

### 4.3 d-dimensional Dirac algebra and color

| Claim | Declaration | Status |
|---|---|---|
| Abstract trace rules + contractions | `DiracTraceRules` **[F1.D1a]** | def |
| Two- and four-slash traces | `DiracTraceRules.tr_two` **[F1.D3]**, `.tr_four` **[F1.D4]** | proved |
| Model for every d ∈ ℂ (B14) | `DiracModelD.rules` **[F1.M.5]** | def |
| SU(N) generators exist; C_F, C_A | `sunGenerators_nonempty` **[F1.C10]**, `SUNGenerators.casimir_fundamental` **[F1.C8]**, `.casimir_adjoint` **[F1.C9]** | proved |
| Explicit SU(3), fermion chains | **PR #15** (F2.*, N.C*) | in progress |
| UFO → Lean model layer | **PR #15** (`scripts/ufo2lean.py`) | in progress; UFO source needs lead confirmation |

- Say that `contract` is an abstract linear map: the model also satisfies 4-d identities that do
  not follow from the fields (B14 remark).

### 4.4 Graphs, Feynman rules, light-front variables

| Claim | Declaration | Status |
|---|---|---|
| Finitely many graphs per order | `finite_disGraphs` **[G.23]**, `finite_pdfGraphs` **[G.24]** | proved |
| No double counting of the handbag | `handbagFlip_not_isDIS` **[G.43f]** | proved |
| Real-line integral = residue sum (simple poles) | `LF.integral_rational_eq_residue_sum` **[G.35b]** | proved |
| `cutMeasure` is volume on light-front variables | `cutMeasure` **[G.31a]** | def |
| Graph values and integrand | **[G.34]** `disGraphValue`, **[G.35]** `disIntegrand`, **[G.36]** `pdfGraphValue` | TODO-def |
| Partonic values | **[G.37]**, **[G.38]** | TODO-def |
| `GraphExpr` with `eval` / `evalD`; G.34–G.36 as evaluations | **PR #14** (GE.*) | in progress |
| Light-front loop kernel, contour-deformation Cauchy lemma | **PR #14** (LF.19–LF.26) | in progress |

- Warning for the paper: on PR #14 G.34–G.36 show as `def` while their content sits in TODO-defs
  GE.14/GE.15. Do not report them as filled.
- Labelling factor 1/(nV!·nH!) (Q-D2); ghost cuts kept (Q6).
- **Listing 4**: `FGraph` / `CutGraph` core fields.

### 4.5 Renormalization

| Claim | Declaration | Status |
|---|---|---|
| Pole parts exist and are unique | `exists_polePart` **[R.3]**, `IsPurePole.eq_of_sub_analyticAt` **[R.4]** | proved |
| S_ε zeros; non-zero near 0 | **[R.16]**, **[R.17]** | proved |
| Laurent expansion of Γ at 0 | `Gamma_laurent_zero` **[R.18]** | proved✓ |
| Renormalized PDF → Z ⊗ f | `tendsto_pdfRenEps` **[R.13]**, `pdf_zero` **[R.14]** | sorry |
| Coupling re-expansion | `MSbarScheme.couplingPow` **[H2.d5]** | TODO-def |

### 4.6 Regions and approximators

| Claim | Declaration | Status |
|---|---|---|
| Region definition and order (Q12) | `Region` **[RG.6]**, `Region.le_iff` **[RG.9]** | def / proved |
| Regions of examples computed | **[RG.ex2]**, `handbag_region_unique` **[RG.ex3]** | proved |
| Some DIS graphs have no region / no top region | `catEars_isEmpty_region` **[RG.ex1]**, `exists_disGraph_without_topRegion` **[RG.ex4]** | proved |
| Approximator, region scale | `approx` **[RG.11]**, `regionScale` **[RG.12]** | TODO-def |
| Approximator type on `GraphExpr`; abstract identity I.1–I.3 | **PR #11** | in progress |

### 4.7 Subtraction and assembly: see §5.

Open items for §4: PRs #11, #14, #15; UFO source; Q-G3 (PR #14); Q-I4–Q-I6 (PR #11).

## 5. What is proved
**Purpose.** Give an exact inventory, with no theorem credited beyond its dependencies.

### 5.1 Status counts (`PROGRESS.md` at `0c64e09`)

| Kind | Count |
|---|---|
| theorems + lemmas marked proved (includes †) | 500 |
| theorems with `sorry` | 13 |
| TODO-defs | 11 |
| other definitions/structures/instances/inductives | 216 |

- README says 249 proved and 145 definitions: stale. Regenerate counts at submission.
- Counts include many small auxiliary lemmas; do not use them as a measure of physics progress.

The 13 `sorry` theorems: A.2, A.3, R.15, P4, P0.M2, P0b, P0a.4, P5.1, P5.F, P5, R.13, R.14, W.1b.
The 11 TODO-defs: A.1, P4.d1, G.34, G.34a, G.35, G.36, G.37, G.38, RG.11, RG.12, H2.d5.

### 5.2 Subtraction identity (P2)

| Statement | Declaration | Status |
|---|---|---|
| Recursion unfolds | `Subtraction.subtractionTerm_eq` **[P2.1]** | proved |
| Local form of remainder | `Subtraction.remainder_eq_local` **[P2.2]** | proved |
| Chain (forest) expansion | `Subtraction.subtractionTerm_eq_chainSum` **[P2.4]** | proved |
| Product form on a chain | `Subtraction.remainder_eq_prod_of_linear` **[P2.5]** | proved |
| Exactness | `Subtraction.remainder_eq_zero_of_id` **[P2.6]** | proved |
| Specialized to DIS integrands | `disIntegrand_eq_sum_add_remainder` **[P3.2]** | proved† |

- Any finite poset, additive approximators. State hypotheses of each lemma exactly (P2.5 needs
  linearity and a chain).

### 5.3 Remainder bound (P3): the flagship verified result

| Statement | Declaration | Status |
|---|---|---|
| Abstract bound | `Subtraction.remainder_isBigO_abstract` **[P3.A]** | proved✓ |
| Per graph / summed over graphs | `remainder_isBigO_of_graph` **[P3.e]**, `remainder_bound` **[P3]** | proved† (TODO-defs in statements) |

- Idea: |r| is bounded both by C(λ*/Q)^a E and by C(m/λ*)^b E, hence by the min; integrate with H4.
- Does not use H5 `integrable`, `a_pos` or `b_pos` (review 2026-12-02).
- It is elementary once the hypotheses are right. Say so: the difficulty was in the statement (B7).
- **Listing 5**: the signature of `remainder_isBigO_abstract`. **Fig. 5**: the two bounds vs λ*.

### 5.4 Master integrals
- Massive tadpole `DR.tadpole` **[P0.M1]**, massless tadpole **[P0.M3]**, Euclidean formulas
  `DR.euclidean_scalar` **[P0.M4]**, `euclidean_l2` **[P0.M5]**, `euclidean_l4` **[P0.M6]**:
  proved. Bubble at r = 0 `DR.radialDimReg_bubble` **[P0.FP.6]**: proved.
- Completing the square **[P0.M8]**: proved from Wilson axioms, which `radialDimReg` is not yet
  shown to satisfy.
- Massless bubble **[P0.M2]**: sorry.

### 5.5 Ward identities

| Statement | Declaration | Status |
|---|---|---|
| One-gluon line identity | `DiracTraceRules.ward_one_gluon` **[P1a]** | proved |
| Two-gluon abelian, on-shell line | `ward_two_gluons_onShell` **[P1b]** | proved |
| Current Ward identity Z₁^γ = Z₂ | `ct_ctCurrent_eq_ctQuark` **[W.1]** | **proved†**: uses `disSum_two_eq_wardPole` **[W.1b]** (sorry) |
| Graph-level Ward identity (P1) | not written | needs G.35, RG.11 |

- These are algebraic identities on a fermion line, not the graph-level statement.

### 5.6 Quark self-energy and scheme constants (in progress)
- On `main`, `quarkSelfEnergy` **[G.34a]** is a TODO-def.
- **PR #12**: body filled; closed form `SE.quarkSelfEnergy_radialDimReg`, finiteness for MS-bar
  δ₂, and H2 + `se_finite` forcing `ct (ctQuark f 1)`. Reported proved on that branch.
- **PR #13**: tuned-subtraction masses μ_V² = μ_r² e², μ_Σ² = μ_r² e⁻¹;
  `tendsto_tuned_sub_msbar` **[G.35s.1]**. Reported proved on that branch.
- `[DECISION D8: include PR results in the paper — default chosen: only once merged; keep this
  subsection as a placeholder.]`

### 5.7 Convolution, kinematics
- `conv` **[R.8]** with `conv_deltaOne` **[R.9]** and `conv_zero` **[R.10]**: proved.
  **No associativity or commutativity is formalized.** README's "convolution algebra" overstates
  this; the paper should not repeat it.
- Light-cone: `LC.dot_ofMink` **[F1.13]**, `LC.collinearProj_idem` **[F1.15]**: proved.

### 5.8 Assembly skeleton

| Statement | Declaration | Status |
|---|---|---|
| Split of F into remainder + region terms | `F_eq_remainder_add_regionTerms` **[R.15]** | sorry |
| Region terms → C ⊗ f | `tendsto_sum_regionTermValue` **[P4]** | sorry |
| P5.1 for one (T, k, i, x) from R.15, P4, P3 | `oneLoop_bound_of_R15_P4_P3` **[P5.1a]** | **proved†** (calls both sorries) |
| Coefficient functions | `coeff` **[A.1]**; **[A.2]**, **[A.3]** | TODO-def; sorry |

- P5.1a is not P5.1: it uses `coeff` per instance and does not give the `Regular` conjunct
  (needs A.3).

**Fig. 6**: dependency graph of P5.1, nodes coloured by status.

Open items: PRs #11–#14; scheme lemma ∑_Γ(disGraphValue − DR[disIntegrand]) → 0 (not yet stated).

## 6. What formalization found
**Purpose.** The main scientific content: where plausible statements were wrong or incomplete.

Presentation:
- `[DECISION D9: which blockers get full treatment — default chosen: B9, B10, B11, B12/B16, B7,
  B15/B19 in the text; the rest in a table.]`
- `[DECISION D10: attribution of "found by formalization" — default chosen: separate three modes:
  found by Lean proof/counterexample; found by review while stating; known from the literature.]`
- Be exact: most items were found by reading statements (agents and review), then in some cases
  certified in Lean. B5 is Collins's own observation, not a discovery of this project.

### 6.1 Summary table

| ID | Original statement | Why it fails | Fix / decision | State |
|---|---|---|---|---|
| B1 | H5 integrability at d = 4 for all terms | region terms UV divergent; theorem could be vacuous | integrable only for integrand and remainder; region terms in dim reg (one loop) | all-order open (Q10) |
| B2 | theorem for all μ | junk values at μ ≤ 0 | 0 < μ_r, μ_f (Q16) | resolved |
| B3 | radial construction is linear | r ≥ 1: empty convergence strip gives 0 | continue IR and UV separately; split at every singular point | **open** (repair pending) |
| B4 | (status) | TODO-defs leave meaning unfixed | fill them | open |
| B5 | graph-by-graph Ward identity gives Wilson lines | Collins §11.3.2: non-abelian remainder | not needed at one loop; all orders → Q18 | open (all orders) |
| B6 | all-order theorems follow from H4/H5 | H4/H5 say nothing for k ≥ 3 | P5.1 is the target | open |
| B7 | one-loop region posets are chains | cat's ears; diamond; counter-model to old H5 ⇒ P3 | multi-scale H4/H5 | resolved |
| B8 | trace rules suffice in d dims | contractions not derivable | add contraction fields | resolved |
| B9 | H2 pole form for all ε | forces all counterterms and Z^{(j≥1)} to 0 | pole form near ε = 0 | resolved |
| B10 | H3 decay with some N > 0 | tree PDF can diverge; one target falsifies H2 | any-power decay, leg support, conservation, per-target finiteness | resolved |
| B11 | abstract D obeying Wilson axioms | axioms do not determine graph values | use `radialDimReg`; no Wick rotation | decided; construction work open |
| B12 | R.15 as stated | junk integrals; MS-bar vs integrand subtraction mismatch | `∀ᶠ Q`, add H4/H5; tuned subtractions | restated; proof sorry |
| B13 | accuracy weight at λ* = 0 | Lean's m/0 = 0 | null-set lemma or convention | open (minor) |
| B14 | trace rules consistent at d ≠ 4 | only a d = 4 model | model for every d | resolved |
| B15 | real-contour integrand bounded by H5 | non-pinch ring zeros, 1/t not integrable | contour deformation (b′) | decided, REVISIT, unimplemented |
| B16 | counterterm list complete | no EM-current counterterm; `FiniteFor` false at k = 2 | `ctCurrent` vertex; `se_finite` | done |
| B17 | i0 limit of propagator products | mixed-sign masses not covered | phase T | parked |
| B18 (**PR #11**) | approximator acts on traced scalar integrand | information lost by the trace | structured `GraphExpr` | decided; in progress |
| B19 (**PR #13**) | H5 integrable for real targets | final-state singularity inside target-leg integral | options A/B/C | deferred to phase T |

Note: B18/B19 are in `NOTES/blockers.md` only on their PR branches.

### 6.2 Detailed cases (one subsection each)

**(a) B9: a hypothesis that forbade renormalization.**
- Original: `IsPurePole (fun ε => ct ε / S_ε^j)` for every ε.
- Mechanism: Mathlib sets Γ to 0 at its poles, so S_n = 0 for n = 1, 2, …; x/0 = 0; the pole
  polynomial then has infinitely many roots.
- Fix: `IsPurePoleNear` **[R.1a]**.
- Evidence: `eq_zero_of_isPurePole_div_msbarFactor_pow` **[H2.v3]** proved✓,
  `not_isPurePole_msbarFactor_mul_inv_div` **[H2.v9]** proved✓; **[H2.v10/v11]** proved✓.
- Lesson: totalized functions; test hypotheses with a witness. **Listing 6**: before/after.

**(b) B10: H3 too weak.**
- Decay N ≤ 1 allows a tree-level PDF that diverges; H2 then quantified over all targets, so one
  target falsified it. Per-leg k⁺ support and conservation were missing.
- Physics reading: finiteness is a property of a target, not of a scheme.
- Evidence: argument is on paper (`blockers.md`); non-vacuity of the repair is **[H3.1]** proved✓.

**(c) B11: Wilson's axioms do not fix the graphs.**
- Axioms constrain the functional only on Gaussians and Euclidean propagator products; graph
  integrands contain T.amp and Minkowski denominators.
- Fix: theorem refers to the construction. Consequence: B3 now matters for the meaning of the
  statement. No Lean certificate.

**(d) B12 and B16: R.15 and the missing counterterm.**
- Junk integral: `B12Report.inv_junk` **[B12.v1]** proved (mechanism only, on x⁻¹; no Lean
  counterexample to R.15 itself, which needs the TODO-defs).
- Scheme mismatch: a finite renormalization separates MS-bar F from integrand subtractions.
- B16: δ₂ was included without its partner δ₁^γ. A bookkeeping mismatch, **not** a physical
  divergence (lead's note); say it that way. Hand analysis; `FiniteFor` false at k = 2.
- Follow-on: one-loop finiteness alone cannot give Z₁^γ = Z₂; H1 gained `se_finite`; then W.1
  (proved†).

**(e) B7: region posets.** `RG.ex1`, `RG.ex4`; the diamond with a four-leg target; the
counter-model to single-scale H5 is in Agent C's report. I found no Lean version of it; call it a
paper argument.

**(f) B15, B19: pointwise bounds versus distributions.**
- H4/H5 are pointwise absolute bounds; Minkowski integrands are distributions.
- k⁻ integrals first handles collinear targets (outcome (i), Agent G); timelike legs give ring
  zeros; absolute bounds uniform in η fail (log 1/η); contour deformation chosen.
- B19: cancellation between real and virtual is a plus distribution in a target-leg variable.
- This is the most interesting open physics point. **Fig. 7**: ring zero and detour.
- All computations here are hand/sympy, not Lean (PR #14's Cauchy lemma is in progress).

**(g) B3 and B18** (short): a definition that is not linear; a representation that forgot the
information the approximator needs.

Open items: lead review of every physics sentence in §6; B1, B3, B5, B13, B15, B19.

## 7. Conventions and scheme conversion
**Purpose.** Let a physicist map DISFact results to their own conventions.

Reuse `docs/paper-notes/scheme-conversion.md` (§§1–3) as the text; do not rewrite it.

| Topic | Decision |
|---|---|
| complex d | Q0 |
| metric, light-cone | Q1 |
| Dirac algebra, no γ₅ | Q2 |
| expansion parameter, bare coupling | Q3, amended by Q-D6 |
| Feynman rules (FeynRules SM), sign of D_μ | Q4 |
| gauge order | Q5 |
| ghost cuts | Q6 |
| Wilson lines, PDF normalization, CDR | Q7 |
| S_ε (Collins) | Q8 |
| frame, projectors | Q9 |
| coefficient-function space | Q15 |
| two scales | Q16 |
| target indices, SU(3) | Q17 |
| LSZ, instantaneous terms | Q-G1, Q-G2 |
| EM current counterterm; subtraction scheme; d-dim Dirac in subtractions | Q-M1, Q-M2, Q-M3 |
| contour deformation | Q-B15 |

- Claim: (4πe^{−γ_E})^ε and Collins's S_ε agree at ε = 0 to all orders; MS differs.
  **Not formalized** (scheme-conversion §4 lists candidate lemmas). Label it as an analytic
  argument.
- `[DECISION D11: cite the project lead's thesis appendix for the coupling re-expansion — default
  chosen: yes, after checking the reference.]`

Table: the coupling-rescaling table of scheme-conversion §2.
Open items: `couplingPow` TODO-def; Q-G3 (PR #14).

## 8. Methodology: AI-assisted multi-agent workflow
**Purpose.** Report factually how the work was done and what guarded against error.

Observable facts (re-derive at submission):
- `main` history: 124 commits dated 2026-12-02 and 2026-12-03; git authors "Josh Isaacson" (69)
  and "Claude" (55); 109 "Co-Authored-By: Claude Opus 5.5" trailers. Authorship metadata does not
  measure who did what, and repo dates do not show when the blueprint work began.
- PRs #1–#10 merged; #11–#15 open drafts.
- Parallel agents (labelled A–N in notes and branches), each with a work report or PR.
- Rules (`CLAUDE.md`): blueprint is the source of truth; no changing approved statements; no
  `axiom`, `admit`, `native_decide`, `implemented_by`; blockers written up instead of weakening;
  convention questions recorded; PR review by the domain expert.
- A read-only review pass recorded B9–B14 (`NOTES/review-2026-12-02.md`).

Claims to make carefully:
- The kernel checks proofs; it does **not** check that statements mean the intended physics. §6 is
  the evidence for why review was needed.
- No `axiom` etc. found by grep of `DISFact/`.
- CI (`.github/workflows/lean_action_ci.yml`) builds; it does **not** run
  `scripts/check_axioms.lean`. The blueprint says CI does. Fix one or the other.
- External numeric checks (sympy, `scripts/b12_dtrace.py` on PR #13) are not Lean proofs.

Table: roles (lead, orchestrator, agents, reviewer) × responsibilities. **Fig. 8**: workflow.

`[DECISION D12: name models/tools and give effort or cost figures — default chosen: name the
model as in commit trailers; no cost figures (none recorded in the repo).]`

Open items: D4, D12; `CLAUDE.md` rule that `lake build` precedes every commit versus docs-only
changes.

## 9. Limitations and roadmap
**Purpose.** State what the work does not do.

Limitations:
- Main theorem unproved; TODO-defs; H4/H5 assumed and only to one loop.
- Satisfiability (§3.5). B3 for P0b. Feynman gauge first.
- Four-dimensional target indices and SU(3) (Q17). Unpolarized photon exchange only, no γ₅.
- H3's decay assumption excludes perturbative tails inside the blob (Q11).
- Axiom check on the main theorem fails by design while `sorry`s remain.

Roadmap (`NOTES/design-hypotheses-roadmap.md`):
1. Finish phase C (collinear partonic): graph values, approximators, C^{(1)}, Z^{(1)}.
2. Scheme lemma, R.15, P4, W.1b; then P5.1.
3. Textbook check of the one-loop F2 quark coefficient (milestone 6).
4. P0b / B3 repair.
5. Phase T: real targets (B15, B17, B19).
6. Replace hypotheses at one loop (H2; H4/H5 graph by graph, Collins §10.7 induction).
7. All orders (P5.F): B5/Q18, B6, Q10; general gauge (P5).
- Future: DGLAP and μ independence corollaries; pp (Drell–Yan) is outside scope.

Open item: Questions for Soper (blueprint list; Q10, Q11, Q18).
`[DECISION D13: mention D. Soper by name as consulted/pending — default chosen: "expert questions
open" without naming, until he agrees.]`

## 10. Related work
**Purpose.** Place the work among formalizations and the factorization literature.

Confirmed to exist by web search (read before citing):
- Tooby-Smith, "HepLean: Digitalising high energy physics", arXiv:2405.08863 (now PhysLean).
- Tooby-Smith, "Formalization of physics index notation in Lean 4", arXiv:2411.07667.
- Tooby-Smith, "Digitalizing Wick's theorem", arXiv:2505.07939.
- Lean 4 formalization of the free field and Glimm–Jaffe axioms, arXiv:2603.15770
  `[CITE? authors/title to be read from arXiv]`.
- Agentic formalization of finite-dimensional quantum mechanics, arXiv:2612.02353 `[CITE? same]`.
- Collins and Rogers, gluon distribution in Feynman gauge, arXiv:0805.1752.
- Collins, Soper, Sterman, "Factorization of Hard Processes in QCD", arXiv:hep-ph/0409313.

Taken from the repo, bibliographic data not verified here:
- `[CITE?]` Collins, *Foundations of Perturbative QCD* (2011).
- `[CITE?]` Wilson 1973; Collins, *Renormalization* (1984); Libby–Sterman 1978;
  Labastida–Sterman 1985; Jaffe 1983; BPHZ/Zimmermann; Peskin–Schroeder App. A; Mathlib.

Candidates to search for:
- `[CITE?]` OPE treatment of DIS; SCET factorization; formalizations in Coq/Isabelle of physics,
  measure theory or analytic continuation; PhysLib/Lean-QuantumInfo; AI-assisted formalization.

- Do not claim "first formalization of a factorization theorem" without a dedicated search.
  `[DECISION D14: priority claim — default chosen: none.]`

Open items: D14; read every listed paper; resolve all `[CITE?]` entries.

## Appendices
- A. Full Lean statements of the main theorem and H2–H5.
- B. Blueprint-ID → Lean-name table, generated from `PROGRESS.md`.
- C. Reproduction: toolchain `v4.36.0`, `lake build`, axiom check; pin a commit/tag.
  `[DECISION D15: archive and license for the cited snapshot — default chosen: tagged release
  plus Zenodo DOI.]`

---

## Claims audit

⚠ = depends on `sorry` or TODO-def, or is otherwise not established.

| # | Headline claim | Evidence | Status | Flag |
|---|---|---|---|---|
| 1 | Factorization is formally **stated** | P5.1, P5.F, P5 | sorry; statements use TODO-defs | ⚠ |
| 2 | Factorization is **proved** | none | not proved | ⚠ do not claim |
| 3 | Subtraction identity on any finite poset | P2.1–P2.6 | proved | |
| 4 | Remainder bound from abstract H4/H5 | P3.A | proved✓ | |
| 5 | Remainder bound for DIS graphs | P3, P3.e | proved† | ⚠ |
| 6 | P5.1 reduces to R.15 and P4 | P5.1a | proved† (per instance) | ⚠ |
| 7 | Dim reg constructed; propagator formulas | P0, P0.13, P0.FP.3 | def / proved | |
| 8 | Construction obeys Wilson's axioms | P0b | sorry, false as defined (B3) | ⚠ do not claim |
| 9 | Hypotheses are non-vacuous | H3.1, H2.v10/v11 | proved✓ for H3 and pole clauses only | ⚠ H4/H5, finiteness not shown |
| 10 | Old H2 forced zero counterterms | H2.v3, H2.v9 | proved✓ | |
| 11 | Ward identities | P1a, P1b | proved (line level) | graph level not stated |
| 12 | Z₁^γ = Z₂ at one loop | W.1 | proved† (W.1b) | ⚠ |
| 13 | SU(N) Casimirs | F1.C8–C10 | proved | |
| 14 | d-dim Dirac rules consistent | F1.M.6 | proved | |
| 15 | Region computations on examples | RG.ex1–ex4 | proved | |
| 16 | Quark self-energy computed | PR #12 | TODO-def on `main` | ⚠ |
| 17 | Scheme constants | PR #13 | not on `main` | ⚠ |
| 18 | Coefficient functions are universal and regular | A.1, A.3, quantifier order | TODO-def / sorry | ⚠ |
| 19 | One-loop coefficient matches textbook | milestone 6 | not started on `main` | ⚠ do not claim |
| 20 | No axioms beyond Lean's three | grep; `check_axioms.lean` | holds only for proved✓ items; main theorem has `sorryAx` | ⚠ |
| 21 | MS-bar variants agree at ε = 0 | scheme-conversion §3 | not formalized | ⚠ analytic argument |
| 22 | Hypotheses are "the standard inputs" | expert judgement | not signed off | ⚠ D7 |

## Deviations from the suggested structure
- Added "Read first" and §3.5: the material does not support a plain non-vacuity argument.
- §5.6 is a placeholder: the self-energy and scheme constants are not on `main`.
- "Convolution algebra" reduced to two lemmas (§5.7).
- Otherwise the suggested section order is kept.
