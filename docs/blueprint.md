# Lean Formalization of DIS Factorization — Statement & Blueprint

Dec 1, 2026 · @Someone

## Purpose and scope

We aim to prove, in Lean 4, leading-twist collinear factorization of the inclusive DIS hadronic tensor order by order in perturbation theory. The proof is conditional on a short, explicit list of analytic hypotheses about leading regions. The deliverable is a proof that the combinatorial and algebraic heart of the Collins–Soper–Sterman argument is correct, with every unproved physics input named as a hypothesis.

Inclusive DIS is the right first target. It involves one hadron, no measured final-state hadrons and no Glauber problem: soft exchanges between target remnants and the final state cancel in the sum over X by unitarity.

|  | In scope (v1) | Out of scope (v1) |
| --- | --- | --- |
| Process | e + h → e + X, one-photon exchange, unpolarized target | Weak currents, polarized DIS, SIDIS, Drell–Yan |
| Observable | Hadronic tensor W^{μν}, structure functions F1, F2 | Cross sections with QED corrections |
| Accuracy | Leading power in m/Q; each fixed order in α\_s | Higher twist, resummation, all-orders convergence |
| Theory | Massless quarks, MS-bar, covariant gauge | Heavy-quark schemes, axial gauge variants |
| Proved | Region subtractions → factorized form; Ward-identity decoupling of longitudinal gluons; convolution algebra; scheme consistency | Leading-region classification, power counting, contour deformation (taken as hypotheses) |

The success test: a theorem `dis_factorization` that compiles with no `sorry`, and whose hypotheses a QCD expert agrees are exactly the standard analytic inputs.

## Informal statement

The structure functions equal a sum over parton flavors of hard coefficients convolved with renormalized parton densities, up to power-suppressed corrections. Conventions follow Collins, *Foundations of Perturbative QCD* (2011), chapters 6–8; check normalizations against the book before freezing the Lean statement.

**Hadronic tensor.** With target momentum P, photon momentum q, Q² = −q² and x = Q²/(2P·q):

```latex
W^{\mu\nu}(P,q) = \frac{1}{4\pi}\int d^4z\, e^{iq\cdot z}\,\langle P|\, j^\mu(z)\, j^\nu(0)\,|P\rangle
```

```latex
W^{\mu\nu} = \Big(-g^{\mu\nu} + \frac{q^\mu q^\nu}{q^2}\Big) F_1(x,Q^2) + \frac{\big(P^\mu - q^\mu \tfrac{P\cdot q}{q^2}\big)\big(P^\nu - q^\nu \tfrac{P\cdot q}{q^2}\big)}{P\cdot q}\, F_2(x,Q^2)
```

**Parton density** (quark; the gluon is analogous with field strengths and an adjoint Wilson line). W is the light-like Wilson line along the minus direction:

```latex
f_{q/h}(\xi,\mu) = \int \frac{dw^-}{4\pi}\, e^{-i\xi P^+ w^-}\,\langle P|\, \bar\psi(0,w^-,\mathbf{0}_T)\, \gamma^+\, W[w^-,0]\, \psi(0)\,|P\rangle_{\overline{\rm MS},\,\mu}
```

**Theorem (leading-twist factorization).** For i = 1, 2:

```latex
F_i(x,Q^2) = \sum_{a} \int_x^1 \frac{d\xi}{\xi}\; C_{i,a}\!\Big(\frac{x}{\xi}, \frac{\mu}{Q}, \alpha_s(\mu)\Big)\, f_{a/h}(\xi,\mu) \;+\; O\!\Big(\big(\tfrac{m}{Q}\big)^{p}\Big)
```

Here a runs over quarks, antiquarks and the gluon. C is infrared-safe and computable order by order, and the error is power suppressed, with p = 2 at twist four. Normalization factors such as x versus 1 between F\_1 and F\_2 are left to the definitions chapter.

**What "perturbative" means here.** Lean cannot talk about a real proton. Following Collins, the target enters as a generic target subgraph: an arbitrary amplitude with assumed support and collinear-scaling properties, coupled to the rest by parton lines. The theorem then holds graph by graph, at each order in α\_s, for every target subgraph obeying those properties. The error term means a bound of the form C·(m/Q)^p·log^k(Q/m) as Q → ∞ at fixed x.

## Formal statement

The Lean theorem says there exist target-independent coefficient functions such that, for every admissible target subgraph and every order k, the order-k structure function minus the order-k factorized sum is O((m/Q)^p log^k(Q/m)) as Q → ∞. The order of the quantifiers carries the physics: C is chosen before the target, which is what universality means.

### Objects

- **Cut graph** Γ: a QCD Feynman graph for the forward virtual Compton amplitude with a final-state cut, built from a finite set of vertices and propagators with QCD Feynman rules (covariant gauge, ghosts). Order k means k powers of g\_s/(4π) = √a\_s outside the target subgraph (decision Q-D6, 2026-12-02): odd k is allowed, e.g. the O(g) Wilson-line term from a target with an extra gluon leg. Coefficient functions and Z stay indexed by powers of a\_s = α\_s/(4π). Each graph is counted once (`target_side`) and carries the labelling factor 1/(nV!·nH!). Cut lines are integrated with an on-shell cut measure (`cutMeasure`).
- **Target subgraph** T: an abstract amplitude with two (or more) parton legs. It is not built from Feynman rules, only constrained by hypothesis H3.
- **Regulated integral**: dimensional regularization, constructed by radial continuation (subsection below) and proved to obey Wilson's axioms (linearity, translation invariance, scaling, normalization).
- **Region** R of Γ: a split into a hard subgraph H, which contains both currents, and a target-collinear subgraph A, joined by one physically polarized parton on each side of the cut plus any number of longitudinally polarized (A⁺) collinear gluons.
- **Approximator** T\_R: the collinear approximation for region R. It projects parton momenta entering H onto the plus direction and spinors with γ⁺γ⁻/4, and applies the Grammer–Yennie (K-gluon) replacement to the A⁺ gluons.
- **PDF graphs**: graphs of the light-cone operator in the informal statement, with Wilson-line Feynman rules, renormalized in MS-bar.

### Hypotheses (assumed, stated as Lean structures)

| ID | Content | Standard source | Plan |
| --- | --- | --- | --- |
| H1 | A dim-reg functional exists obeying Wilson's axioms, and graph integrals with UV counterterms are finite at ε → 0 (finiteness assumed per target through order K, `ren.FiniteFor T K`, decisions 2026-12-02 and 2026-12-03: the one-loop theorem assumes K = 2, the all-order theorems every K) | Wilson 1973; Collins 1984; finiteness: 't Hooft 1971, 't Hooft–Veltman 1972, Becchi–Rouet–Stora 1976, Breitenlohner–Maison 1977 (UV); Kinoshita 1962, Lee–Nauenberg 1964 (KLN, IR poles in the sum over cuts); Collins–Soper 1982 (PDF operators) | Construct by radial continuation (below); the main theorem uses this construction itself, not an arbitrary functional obeying the axioms (decision 2026-12-02, B11); assume only finiteness after counterterms, per target |
| H2 | MS-bar renormalization of QCD and of the PDF operator: counterterms exist and are local, and the renormalized operator is multiplicatively renormalizable in the convolution sense; between quarks and antiquarks the one-loop PDF kernel is Z⁽¹⁾\_ab = −δ\_ab S\_ε P⁽⁰⁾\_qq/ε near ε = 0 (decision 2026-12-26, B132 option (A)) | Collins 1984; BPHZ/Zimmermann | Assume; check combinatorics against the forest formula |
| H3 | Target subgraph T has collinear scaling: its legs carry momenta with k⁻, k\_T suppressed relative to k⁺, with support 0 < k⁺/P⁺ ≤ 1 for the total left plus momentum and \|k⁺\| ≤ P⁺ for every leg; momentum is conserved across the cut (decision 2026-12-02: momentum conservation in the hadron's infinite-momentum frame); the amplitude falls off faster than any power of the leg virtualities \|k²\| and of k\_T² in units of m² at a fixed margin of the total plus fraction from ξ = 1, and like one power N₀ > 3/2 per leg uniformly up to ξ = 1 (decisions 2026-12-02 and 2026-12-29, Q-H3-LARGEX: allows a stable target whose PDF falls like a power of 1 − ξ), and may grow like \|k⁺/P⁺\|^{η−1} at small k⁺ with 1/2 < η ≤ 1 (decisions 2026-12-03, condition 4 option (b), REVISIT, and 2026-12-29: allows on-shell wee partons and PDFs that rise as ξ → 0); it is Hölder continuous in the leg momenta (collinear units) in the interior of its support (decision 2026-12-03, B19 option (A): pointwise-in-x factorization needs a smooth target, Collins 2011 §11.2.1), and also where any set of its gluon legs reaches k⁺ = 0, also at the same time, with the quark legs in the interior (decisions 2026-12-18, B82 option (A′), one gluon; 2026-12-26, B134 option (A), several gluons); there, at a fixed margin of the total plus fraction, the amplitude does not grow in these gluon momenta, and the constant of the Hölder estimate grows at most like a power of the inverse margin when a quark leg reaches k⁺ = 0 or a leg reaches ±P⁺ (decision 2026-12-28, B161 option (A)); there the amplitude also falls off in the total momentum K leaving T on the left (|K²| and K\_T² in units of m², like a leg) and faster than the first power in the gluon minus momenta (decision 2026-12-28, B165 option (A) modified); the total momentum leaving T on the left of the cut has square ≤ 0, as for a stable target (decision 2026-12-24, Q-TIMELIKE option (A)) | Collins 2011, target-jet properties; §11.2.1 | Assume |
| H4 | Leading regions and power counting: an envelope E ≥ 0 for each graph such that ∫ min((λ\*/Q)^a, (m/λ\*)^b) E dμ\_cut is power suppressed. Here λ\* is the collinear scale, the smallest radial variable λ\_R over the non-maximal regions R (or Q if there are none). Stated through one loop (k ≤ 2) Stated per target and assumed for each target obeying H3 (decision 2026-12-02) | Libby–Sterman 1978; Collins 2011 §10.7 | Assume; this is the main analytic input |
| H5 | Approximator accuracy relative to E, almost everywhere: (collinear) once the non-maximal regions are subtracted, the integrand is ≤ C (λ\*/Q)^a E, and so are the maximal-region terms; (hard) the remainder is ≤ C (m/λ\*)^b E; the integrand and remainder are integrable. Stated through one loop. This replaces the single-scale version, because one-loop region posets need not be chains. Stated per target (decision 2026-12-02) | Collins 2011 §§10.1, 10.7 | Assume; all-order form open (Q10) |

### Dimensional regularization by radial continuation

H1's functional is built, not assumed: write the integral in spherical coordinates, do the angular integral in closed form, and continue the radial integral analytically in d.

1. **Split the space.** Let V be the span of the external momenta (integer dimension r). On the orthogonal complement the integrand depends only on |k⊥|. In collinear factorization the complement is essentially the transverse space, so the continued integral is the k\_T integral in d − 2 dimensions.
2. **Angular part.** Use the area of the unit sphere for complex dimension s = d − r:

```latex
\int d^{s}k_\perp\, f(|k_\perp|) \;:=\; \frac{2\pi^{s/2}}{\Gamma(s/2)} \int_0^\infty dr\; r^{s-1} f(r)
```

3. **Radial part.** Split the radial integral at r = λ. The UV piece converges for Re s below some bound and the IR piece above another. Continue each meromorphically **from its own half-plane** and add (decision 2026-12-02, `NOTES/design-dimreg.md`). The result does not depend on λ, and in a scaleless integral the 1/ε\_UV and 1/ε\_IR poles cancel to 0. The master integrals, Feynman parameters and d-dimensional numerator algebra follow Peskin & Schroeder App. A.3–A.4.
4. **Consistency.** Prove that at integer s inside the convergence domain the definition agrees with Lebesgue integration. Mathlib has polar decomposition of volume on ℝⁿ (unit sphere × radius) and the complex Gamma function. Then prove Wilson's axioms. Uniqueness comes from the definition and the axioms, not from the integer values, since those alone do not fix a continuation.
5. **Minkowski signature.** Continue only the Euclidean transverse directions. The light-cone components k⁺, k⁻ stay as ordinary integrals, so no Wick rotation is needed.

### To be proved

| ID | Statement | Depends on |
| --- | --- | --- |
| P1 | Graphical Ward identity: summed over attachments, A⁺ gluons leaving A and attaching to H equal attachments to an eikonal (Wilson) line | Feynman rules, BRST/Slavnov–Taylor at graph level |
| P2 | Subtraction identity: with C\_R Γ = T\_R(Γ − Σ\_{R' < R} C\_{R'} Γ), the sum over regions reproduces Γ up to a remainder | Region poset only (pure combinatorics) |
| P3 | Remainder bound: the remainder in P2 is power suppressed | P2, H4, H5 |
| P4 | Assembly: after P1, the sum of C\_R terms over all graphs reorganizes into C ⊗ f, with C target-independent and f the MS-bar PDF | P1, P2, H2, H3 (in Lean, P1 is not yet used by P4; all-order route #56) |
| P5 | Main theorem | P3, P4 |

### Main theorem (Lean sketch)

```lean
theorem dis_factorization                       -- dim reg: the construction radialDimReg (H1)
    (ren : MSbarScheme radialDimReg) (hren : ren.Valid) :  -- H2
    ∃ C : ℕ → StructFn → Parton → ℝ → ℝ → CoeffFn,   -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧
    ∀ (T : TargetSubgraph) (hT : T.CollinearScaling)   -- H3
      (hfin : ∀ K, ren.FiniteFor T K)                  -- H1 finiteness, per target
      (hLR : LeadingRegions.InclusiveDIS ren T)        -- H4, per target
      (hPC : ApproximatorBounds ren T hLR),            -- H5, per target
    ∀ (k : ℕ) (i : StructFn) (x : Ioo (0:ℝ) 1) (μr μf : ℝ), 0 < μr → 0 < μf →
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k/2 + 1), ∑ a : Parton,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2*j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N)
```

The sketch uses Mathlib's `Asymptotics.IsBigO` (`=O[atTop]`). `F ren T k i` is the order-k contribution (power of g\_s/(4π)) to structure function i, and `pdf ... (k − 2j)` is the order-(k−2j) PDF of the same target, at factorization scale μ\_f and expanded in α\_s(μ\_r). C^(j) is the coefficient of a\_s^j, so the sum over j is the Cauchy product of the two series. The factor `i.weight x` is 1 for F1 and x for F2, so the formula reads F₂(x) = x Σ C₂ ⊗ f with F₂ the physical structure function (decision 2026-12-04, B26). The current proof target is `dis_factorization_oneLoop` (k ≤ 2, Feynman gauge). After it come `dis_factorization_feynmanGauge` (all k) and `dis_factorization` (general covariant gauge). The hypotheses are bundled as structures rather than declared with Lean's `axiom`, so the theorem is visibly conditional and cannot introduce an inconsistency.

**Joint non-vacuity (P5.V, decision 2026-12-03).** A conditional theorem says nothing if its hypotheses can only be met by a trivial target: the zero amplitude satisfies H3–H5 and finiteness. `oneLoop_hypotheses_nonvacuous` states that for every theory in Feynman gauge there is one valid scheme such that, for every flavor f with nonzero charge (condition added 2026-12-29, B135), one target satisfies H2, H3, H1 finiteness through K = 2, H4 and H5 at once, with a nonzero tree-level quark density and a nonzero g\_s⁰ structure function. The intended witnesses are proved separately: every one-loop MS-bar scheme `MSbarScheme.oneLoop c P` with δ₁ = δ₂ and the quark block P\_ab = −δ\_ab P⁽⁰⁾\_qq is valid (H2.v14), and the quark-only Gaussian `gaussQuarkTarget` (amplitude (γ⁻)\_{ij} δ\_{cc'} exp(−(\|k⁻\| + k\_T²)) on the quark pair, zero on every other leg list) obeys every clause of H3 except the spacelike one, with tree-level density 6 at k = (½, 0, 0) (H3.1.e, H3.1.f). P5.V, and since 2026-12-24 H3.1, use the spacelike variant `spacelikeQuarkTarget` (decision 2026-12-04, Q-H3-witness amendment; Q-TIMELIKE): `gaussQuarkTarget` times the Lipschitz cutoff ∏ⱼ ψ(kⱼ⁻), ψ(u) = min(1, max(0, −u)), so every leg on its support has k⁺ > 0, k⁻ < 0 and k² < 0 (H3.1.i), and every one-loop external invariant is spacelike or lightlike (no B15 ring zeros, no B17 mixed-sign i0 limits). It obeys H3 by the momentum-dependent weight lemma H3.3 (H3.1.h), with tree-level density 6e⁻² at k = (½, −1, 0) (H3.1.j). Its density does not vanish at ξ = 1, where `pdf_finite` then fails, so the witness of P5.V is this target times 1 − k⁺/P⁺ per leg, with quark density ∝ (1 − ξ)² (decision 2026-12-29). The scheme has gluon entries 0 until the gluon channel is evaluated (B138). First target: P5.V.1 (`oneLoop_graphRemainder_hypotheses_nonvacuous`, proved 2026-12-30), the same statement with `GraphRemainderSuppressed` (P5.S.d2) in place of H4 and H5. P5.V itself, with H4 and H5, is open. Plan: `NOTES/plan-nonvacuity.md`.

## Blueprint outline

The blueprint has nine chapters. Physics assumptions enter only in chapter 4 (renormalization) and chapter 5 (regions), so every other chapter is fully proved in Lean.

&#91;embedded content: blueprint dependency graph · 9 chapters\]

Arrows point from a chapter to the chapters that use it. Each chapter becomes one LaTeX blueprint chapter and one Lean namespace, with every definition and lemma tagged to its Lean name.

1. **Foundations.** Minkowski space and light-cone coordinates; the Dirac algebra in d dimensions with trace rules stated axiomatically (no γ5 is needed for unpolarized photon DIS); SU(3) color factors C\_F, C\_A, T\_F. Builds on Mathlib's `CliffordAlgebra` and Lie algebra libraries.
2. **Dimensional regularization.** The radial-continuation definition (P0), agreement with Lebesgue integration at integer dimension (P0a), Wilson's axioms (P0b), and vanishing of scaleless integrals (P0c). One-loop master integrals serve as a sanity test.
3. **Feynman graphs.** Cut graphs, QCD Feynman rules in covariant gauge with ghosts, and Wilson-line vertices. Includes the lemma that each order has finitely many graphs, so all sums are finite.
4. **Renormalization.** Statements of H1 and H2. Definitions: the MS-bar counterterm as the pole part in ε, and the renormalized PDF. Lemma: renormalized PDFs have the convolution form Z ⊗ f.
5. **Regions and approximators.** Definitions of a region, the containment order on regions, and the approximator T\_R. Statements of H3, H4 and H5.
6. **Ward identity.** P1, starting from the one-gluon eikonal identity k̸ = (p̸ + k̸) − p̸ and proceeding by induction on the number of attachments, with ghost terms handled explicitly.
7. **Subtractions.** Definition of C\_R. P2 is a telescoping identity over the region order (pure combinatorics). P3 is the remainder bound.
8. **PDFs and coefficient functions.** Definition of C from partonic targets with subtractions; the lemma that C is target-independent; P4, the assembly into C ⊗ f.
9. **Main theorem.** P5, `dis_factorization`. Corollaries: the one-loop quark coefficient for F2 must match the textbook result (a check on the definitions), and later, independence of μ and DGLAP evolution.

## Lean project architecture

The project is a single Lean 4 package, `DISFact`, pinned to one Mathlib release, with one folder per blueprint chapter and a `leanblueprint` LaTeX source alongside it.

```text
DISFact/
  Foundations/   Minkowski, LightCone, Dirac, Color
  DimReg/        Radial, Continuation, WilsonAxioms, MasterIntegrals
  Graphs/        Graph, CutGraph, FeynmanRules, WilsonLine
  Renorm/        Hypotheses, MSbar, PDF
  Regions/       Region, Approximator, Hypotheses
  Ward/          Eikonal, WardIdentity
  Subtraction/   Identity, Remainder
  Assembly/      Coefficient, Factorize
  Main.lean      dis_factorization
blueprint/       LaTeX source, dependency graph, Lean links
```

**Design choices**

- **Hypotheses are structures, not axioms.** H1–H5 are `structure`s passed as arguments to the main theorem. Continuous integration runs `#print axioms dis_factorization` and fails if anything beyond Lean's three standard axioms appears.
- **Perturbation theory without convergence.** Every quantity is a sequence indexed by the order n, and products are Cauchy products. The series in α\_s is never summed, so no convergence question arises.
- **Scalar integrands early.** Contract W^{μν} with the F1 and F2 projectors and take Dirac and color traces before integrating. Regulated integrals then act on ℂ-valued functions, which keeps the dim-reg chapter simple.
- **Custom graph type.** Mathlib's `SimpleGraph` lacks multi-edges, external legs and self-loops. We define graphs by half-edges and check whether PhysLean's Feynman-diagram structures can be reused.
- **The dimension is a complex number.** It is d : ℂ throughout, with ε defined by d = 4 − 2ε.

**Mathlib pieces we expect to use**

| Need | Mathlib area |
| --- | --- |
| Polar decomposition of volume on ℝⁿ | Measure theory: unit-sphere × radius homeomorphism, `Measure.toSphere` |
| Unit-sphere area, Γ function | `Complex.Gamma`, volume of balls in inner-product spaces |
| Meromorphic continuation, identity theorem | Complex analysis: analytic functions, `MeromorphicAt` |
| Error terms | `Asymptotics.IsBigO`, `Filter.atTop` |
| Dirac algebra, SU(3) | `CliffordAlgebra`, Lie algebras, matrices |
| Convolutions on (0, 1\] | Interval integrals, Mellin transform |

The exact Mathlib declaration names change between releases, so we confirm them against the pinned version when the project is set up.

## Open questions and milestones

The most important question for Soper is whether H4 and H5 are stated at the right strength: weak enough to be accepted as standard, and strong enough that P3 follows.

**Questions for Soper**

- [ ] **H4, leading regions.** For inclusive DIS, is "no soft subgraph and no final-state jet pinch after summing cuts" the right statement? Or should we work with the uncut forward Compton amplitude and deform contours there?
- [ ] **H5, the approximator estimate.** What is the minimal bound on T\_R that makes the nested subtractions work? Are there known gaps in the published argument?
- [ ] **Regions or OPE?** For DIS specifically, the operator product expansion gives factorization of moments, with Zimmermann's normal products as a rigorous base. Is it worth formalizing that route first, or should we go straight to the region argument that generalizes to Drell–Yan?
- [ ] **H3, the target subgraph.** Is collinear scaling with support in 0 < ξ ≤ 1 enough, or do we also need analyticity of the target amplitude in k⁻ for contour arguments? *Partly answered (2026-12-03):* Hölder continuity in the interior of the support is added (B19, option (A)). The decay is in the leg virtualities and k\_T, with an integrable \|k⁺\|^{η−1} growth at small k⁺ (2026-12-03, option (b), REVISIT). A colour-singlet clause (global SU(3) invariance; gauge invariance of the results kept as a check) is decided, to be added after the SU(3) model layer (`NOTES/questions.md` Q-H3-colour). Analyticity is not needed for B15, where the contour is deformed only in internal (non-target) loop variables (option (b′)).
- [ ] **Gauge choice.** Covariant gauge needs P1 with ghosts. Light-cone gauge removes the A⁺ gluons but brings spurious 1/k⁺ singularities. Which is the better first formalization?
- [ ] **Dim reg.** Is continuing only the transverse dimensions, as in the radial construction, compatible with every step of Collins's treatment of PDF renormalization?

**Milestones** (in order; each ends with `lake build` passing)

1. **Statement frozen.** Skeleton compiles with `sorry` everywhere except definitions; Soper and you sign off on H1–H5 and the main theorem.
2. **Dim reg done.** Chapters 1–2 proved with no `sorry`, including P0 and the one-loop master integrals.
3. **Graphs and Ward identity.** Chapters 3 and 6, including P1 with ghosts.
4. **Subtractions.** Chapter 7: P2 (combinatorics) and P3 (from H4, H5). Both done for the one-loop H4/H5 (2026-12-02).
5. **Main theorem.** Chapters 8–9: P4 and P5 proved, with no `sorry` anywhere, and `#print axioms` clean.
6. **Sanity checks.** The one-loop quark coefficient for F2 from the Lean definitions matches the textbook MS-bar result; the DGLAP corollary follows.
