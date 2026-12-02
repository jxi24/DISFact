# Blockers

Statements that look false, unprovable or vacuous as currently written, with the reason.
Each must be resolved (by the project lead, or by an approved redesign) before its proof is attempted.

## B1 — H5 `integrable` may be unsatisfiable at d = 4 (risk: vacuous main theorem)

*Affects:* `ApproximatorBounds.integrable` (H5), `F_eq_remainder_add_regionTerms` [R.15], `tendsto_sum_regionTermValue` [P4].

H4/H5 are stated on 4-dimensional integrands (`disIntegrand`, [G.35]). But the collinear-approximated
terms `C_R Γ` contain the k_T integral of the PDF-like factor, which is UV divergent at d = 4.
Collins regulates it in dim reg and removes it with the MS-bar PDF counterterm. If `disIntegrand` is
only UV-renormalized in the QCD sense, `Integrable (regionTerm …)` fails. Then H5 is false, and the main
theorem holds vacuously. Options:
(a) state H4/H5 at ε ≠ 0 with region neighborhoods defined on the light-cone components and the
    radial |k_T| (compatible with the split-at-ρ₀ construction);
(b) define `disIntegrand`/`approx` with integrand-level UV subtractions for the collinear factors and
    prove they reproduce MS-bar up to a finite, target-independent renormalization;
(c) another formulation from D. Soper. → `NOTES/questions.md` Q10.

*Collins (2011), checked 2026-12-02 (`refs/collins-foundations-pqcd.pdf`):* §10.1.4 (p. 317):
"a natural definition of the approximator can lead to extra UV divergences, which are to be removed
by renormalization of parton densities … Therefore we define the approximator to include such
renormalization." A cutoff is the stated alternative (§8.3.1), rejected beyond LO. The remainder
(10.5) `r(Γ) = Γ − Σ_R C_R Γ` is therefore built from renormalized (dim-reg) objects, and power
counting is done "close to ε = 0, ignoring changes in exponents of order ε" (§10.1.2). So the
Collins-faithful version is: region terms include MS-bar PDF counterterms, live at ε ≠ 0, and the
remainder estimate is on the renormalized remainder as ε → 0. The proposed mixed formulation
(4-d remainder) is not what Collins does beyond one loop.

*Decision (project lead, 2026-12-02):* first milestone `dis_factorization_oneLoop` [P5.1] (n ≤ 1,
Feynman gauge) with the mixed formulation, which is exact at one loop: H5 `integrable` now asks
for the integrand and the remainder only (not individual region terms); region terms are
integrated in dim reg with MS-bar PDF renormalization (`regionTermValue` [P4.d1]); R.15 is the
split `F = ∑∫ remainder + lim_ε ∑ regionTermValue` for n ≤ 1; P4 is the ε → 0 limit of the
dim-reg region terms. All-order formulation of H4/H5 → D. Soper (Q10).

## B2 — main theorem at μ ≤ 0 — RESOLVED (Q16: `0 < μr`, `0 < μf` added)

*Affects:* `dis_factorization` [P5].

The blueprint sketch quantifies over all `μ : ℝ`. For μ ≤ 0, `log μ` and `μ^{2ε}` are Lean junk values.
The ε → 0 limits in `F` and `pdf` (`limUnder`) need not exist, so both sides are arbitrary junk and the
statement is probably unprovable. A hypothesis `0 < μ` would fix this. It changes the approved shape,
so it needs approval → Q16.

## B3 — `radialDimReg` violates linearity for r ≥ 1 (definition to redesign; P0b statement unchanged)

*Affects:* `radialDimReg` [P0], `radialDimReg_wilsonAxioms` [P0b].

For r ≥ 1 parallel dimensions the construction continues the |k_⊥| integral radially. Then it takes the
meromorphic continuation of the v-integral from the open set where that integral converges absolutely
(`splitConvergence`). Take a scaleless summand f = (v² + k_⊥²)^{−1} (r = 1). After the k_⊥ continuation it
behaves like |v|^{s−3}, so its v-integral converges for no s. Then for f + g with g massive, the
convergence set is empty and the value is 0, not I(g). Linearity fails, so P0b is false for this
definition. Proposed fix (Agent A, wave 1): define the functional on the generators (translated,
rescaled Gaussians and propagator products), where each has a nonempty convergence strip or is
scaleless (value 0). Extend linearly, and prove well-definedness. Or continue in the full radius
|k| rather than |k_⊥|. The r = 0 case (all one-loop tadpole-type integrals) is not affected.

## B4 — status: the main theorem's content waits on 10 TODO-defs

Not a falsity, but until these are filled the statement of `dis_factorization` has no fixed
meaning: `disGraphValue`, `disIntegrand`, `pdfGraphValue`, `partonicDISValue`,
`partonicPDFValue`, `approx`, `regionNbhd`, `coeff`, `couplingPow`, `regionTermValue`. Each needs the conventions in `NOTES/questions.md`.

## B5 — the graph-level Ward identity route (P1) is incomplete in QCD, per Collins

*Affects:* P1 (graph-level Ward identity), P4 (assembly into `C ⊗ f`), blueprint chapter "Ward".

Collins (2011) §11.3.2 (pp. 407–408): the diagrammatic Ward-identity extraction of K gluons into
Wilson lines (§11.9, Labastida–Sterman 1985) "only applies in the strictly collinear limit. Since
individual contributing graphs are super-leading, this leaves open the possibility that there is a
non-zero remainder of leading power … Collins and Rogers (2008) recently found … that the remainder
is actually non-zero; the pure K-gluon terms contribute to the gluon density, unlike the case in an
abelian gauge theory. So more powerful methods are needed." Collins's QCD proof instead factorizes
the off-shell Green function `T^{μν}_{off-shell}` into a sum over (possibly multilocal) operators
(11.12) and uses BRST invariance (11.13)–(11.17) to restrict them to gauge-invariant ones (plus
BRST-exact and EOM-vanishing operators with zero physical matrix elements, (11.20)).
Consequence: P1/P4 as planned (graph-by-graph Ward identities ⇒ Wilson lines) cannot be proved as
stated for the non-abelian gluon terms. Options: (a) follow Collins's BRST route (needs BRST
formalism and the Joglekar–Lee classification for non-local operators, which Collins notes is not
fully established); (b) prove the abelian case first (Collins §11.3.1, complete); (c) Soper's view.
*Decision (project lead, 2026-12-02):* not needed for the one-loop milestone (abelian-type Ward
identity suffices at O(α_s)); all-order route (BRST vs. Labastida–Sterman diagrammatics) → D. Soper
(Q18).

## B6 — `dis_factorization_feynmanGauge` [P5.F] and `dis_factorization` [P5] are unprovable for now

*Affects:* P5.F, P5.

Since 2026-12-02, H4 and H5 are stated for `n ≤ 1` only (one-loop milestone). They say nothing about
`n ≥ 2`, so the all-order theorems do not follow from them. This is not vacuity: the hypotheses
are weaker than needed, not false. P5.1 (`dis_factorization_oneLoop`) is the current target. P5.F
and P5 wait on the all-order H4/H5 (Q10, Q14) and the K-gluon route (B5, Q18).
