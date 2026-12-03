# Roadmap: turning hypotheses into proofs (after the one-loop result)

Status: PLAN, agreed with the project lead 2026-12-02. It is scheduled for **after**
`dis_factorization_oneLoop` [P5.1] is proved. Nothing here changes the current statements.

The aim is to shrink what the theorem assumes. After step 6, the one-loop theorem would rest only
on the definition of the target class (H3).

## Where each hypothesis stands

| Hyp. | One loop | All orders |
|---|---|---|
| H1 (dim reg, Wilson axioms) | In progress (P0b, `NOTES/design-dimreg.md`). After that it is an assumption in form only | Same: the construction does not depend on the order |
| H2 (MS-bar renormalization) | A concrete computation: one-loop counterterms and `Z^(1)` | BPHZ/Zimmermann (QCD renormalizability): a multi-year formalization, not planned |
| H3 (target collinear scaling) | A definition of the target class, not something to prove. Only non-vacuity (H3.1) is needed | Same |
| H4/H5 (regions, power counting, approximator accuracy) | Provable graph by graph: finitely many graphs with `gPower ≤ 2` (G.23) | A rigorous Libby–Sterman analysis plus Collins §10.7. Research level (Q10, for Soper) |

## Steps (in order)

### 1. H1: a concrete dim reg satisfies Wilson's axioms
P0b `radialDimReg_wilsonAxioms`, with the IR/UV split at every singular point
(`NOTES/design-dimreg.md` §4, decided 2026-12-02).
~~Add a corollary of the main theorem specialized to `radialDimReg`~~ Superseded (project lead,
2026-12-02, B11): the main theorems themselves use `radialDimReg`, so P0b is a property of the
construction rather than a hypothesis, and B3 is done after the massless case works (off the critical path, project lead, 2026-12-02). Concrete
one-loop checks, such as step 3 and the textbook coefficient function, are stated for it, because
the Wilson axioms alone do not fix massive-propagator values.

### 1b. B11 item 2: dim reg on the DIS integrand class (moved forward, 2026-12-02)
Complex masses with `i0`, emission phase space, and blob legs kept 4-dimensional (decided by the
project lead, 2026-12-02). Design: `NOTES/design-dimreg-dis-class.md`. It is a prerequisite for the
one-loop graph values, so it comes before step 3.
Collinear limit first (project lead, 2026-12-03). Phase C, with on-shell collinear target legs
at `r = 0`, covers C⁽¹⁾, Z⁽¹⁾, the counterterms and the region-term hard parts. Phase T (real
target, `k_T ≠ 0`) comes later.

Current wave (phase C graph values, approximators, scheme constants): `NOTES/plan-wave3.md`.

### 2. H3.1: the target class is not empty
Prove `exists_collinearScaling_nontrivial`:
- give an explicit target amplitude with the right support (plus-momentum fraction in (0, 1]);
- give it Gaussian or power-law decay in `k⁻P⁺ + k_T²` on the scale `m²`;
- show its two-quark amplitude is nonzero.

Small: days.

### 3. H2 at one loop
Compute the one-loop counterterms and replace the H2 assumption at `k ≤ 2` by proofs:
- the one-loop QCD counterterms in Feynman gauge: quark and gluon self-energies, the vertex, and
  `Z_g`. Check they are `S_ε` times a pure pole;
- the PDF kernel `Z^(1)_{ab} = P^(0)_{ab}/ε` (LO splitting functions) in Collins's normalization
  (Q3/Q8);
- finiteness at `ε → 0` of the renormalized one-loop DIS and PDF graphs.

Prerequisites:
- the Feynman-rule graph values (TODO-defs G.34–G.38);
- the master integrals: tadpole, bubble, Feynman parameters;
- the d-dimensional Dirac algebra (B8).

Estimate: a few weeks of agent work once the graph values exist. The all-order H2 stays an
assumption.

### 4. Decide the form of the integrand for virtual graphs (i0)
H5's pointwise a.e. bounds cannot hold for a Minkowski-space integrand with `1/(k² + i0)` poles on
the real contour. Proposal, following Collins: do the `k⁻` integral by residues first (light-front
form). The integrand is then a genuine function of real `k⁺` and `k_T`, and the remaining
singularities are pinches or endpoints.

This is a definition decision for `disIntegrand` [G.35] and `cutMeasure` [G.31a].
**DECIDED (project lead, 2026-12-02): do the `k⁻` integrals first (light-front form).** Design:
`NOTES/design-lightfront.md`. Because it is a prerequisite for the one-loop Feynman-rule wave, it
moves ahead of the post-one-loop steps.

### 5. A more primitive H5 at all orders: Collins §10.7 induction
Today H5 bounds composite subtracted integrands: the collinear-subtracted integrand, the
maximal-region terms and the remainder. Replace that with properties of **single approximators**
(Collins §10.7.3–10.7.4):
- the accuracy of `T_R` near its own region, with degradation factors near smaller regions;
- the behaviour of `T_{R'}` on configurations near a region `R₁` that `R'` **overlaps**
  (it coerces the configuration towards `R' ∩ R₁`);
- the same for a region `R'` that **does not intersect** `R₁` (it coerces the configuration to a
  generic point of `R'`, with radial variable of order `Q`).

Then prove Collins's Theorems 1–4 (§10.7.5–10.7.6) abstractly, by induction over the region
poset. Theorem 4 gives the remainder bound for any finite poset.

This is analysis on a finite poset, much like P2 (Agent C). It reuses `Subtraction/Identity.lean`
(chain expansion, local form). It makes H5 checkable one approximator at a time, and it is the most
useful item to bring to Soper.

### 6. H4/H5 at one loop, graph by graph
Prove H4 and H5 (in the step-5 primitive form, or the current form) for every DIS cut graph with
`gPower ≤ 2`:
- **Reusable lemmas first:**
  - a one-loop power-counting lemma;
  - a generic error bound for collinear projections (a Taylor remainder giving about `(λ/Q)^a`);
  - a generic hard-region error bound (about `(m/λ)^b`);
  - explicit light-cone integrals of the min-weight times the envelope, using H3's decay.
- **Then per topology:**
  - the handbag;
  - vertex correction and self-energies;
  - real emission (both orderings);
  - gluon-initiated graphs;
  - K-gluon graphs with three- and four-leg targets, including the "diamond" region poset (B7);
  - graphs with no region (cat's ears).

This is the largest one-loop item, comparable to everything before it. Afterwards the one-loop
theorem depends only on H3, which is a definition.

## Out of scope (recorded for completeness)
- All-order H2 (BPHZ).
- All-order H4: the leading-region classification and power counting via Landau equations.
- The QCD Ward identity beyond graph level (BRST, B5, Q18).

These are the questions for Soper (Q10, Q18).
