# Blockers

Statements that look false, unprovable or vacuous as currently written, with the reason.
Each must be resolved (by the project lead, or by an approved redesign) before its proof is attempted.

## B1 — H5 `integrable` may be unsatisfiable at d = 4 (risk: vacuous main theorem)

*Affects:* `ApproximatorBounds.integrable` (H5), `F_eq_sum_integral` [R.15], `sum_regionTerms_eq_conv` [P4].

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

## B4 — status: the main theorem's content waits on 9 TODO-defs

Not a falsity, but until these are filled the statement of `dis_factorization` has no fixed
meaning: `disGraphValue`, `disIntegrand`, `pdfGraphValue`, `partonicDISValue`,
`partonicPDFValue`, `approx`, `regionNbhd`, `coeff`, `couplingPow`. Each needs the conventions in `NOTES/questions.md`.
