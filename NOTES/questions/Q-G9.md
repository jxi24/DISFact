<!-- section: From Agent N, model layer (2026-12-03, PR #15; all decided) -->
- **Q-G9 — split of the hard loop's transverse integral when the blob legs carry `k_T ≠ 0` [GE.15,
  G.34]. DECIDED (project lead, 2026-12-04, PR #24): option (b), `r = 2`, a split like
  't Hooft–Veltman's.**
  - The hard loop's transverse integral is `D.integral (2 − 2ε) 2`: the physical `l_T ∈ ℝ²` is the
    parallel variable `v`, and `ρ` is the magnitude in the `−2ε` extra dimensions.
  - **Sign settled (project lead, 2026-12-04, #24/#26):** the coefficient is `l_ε²/(d − 4) =
    −ρ²/(d − 4)` (metric `+,−,−,−`). The `ρ²` in the relayed text below was a slip. G's
    `HardSplit` feeds `l_reg² = −ρ²` (27c0306).
  - Agent N (#23): CDR over the extra dimensions only, `l̸_ε M l̸_ε ↦ (ρ²/(d − 4)) (γ^a M γ_a −
    n̸Mn̸̄ − n̸̄Mn̸ + ê̸₁Mê̸₁ + ê̸₂Mê̸₂)`, with odd powers vanishing. N adds the exactness lemma, and
    checks that at `k_T = 0` averaging the physical `l_T` as well gives back the `(d − 2)` CDR
    (same scheme as G.37/G.38, Q-G6 (a)).
  - G: show, by a lemma or a docstring argument, that the `ρ²` coefficient integrated with the
    `−2ε`-dimensional radial measure gives a factor `∝ ε`, so `1/(d − 4) = −1/(2ε)` leaves a
    finite product and the poles of the `r = 0` evaluation. Record the B3 audit (no summand of the
    hard loop is scaleless at fixed `l^±`) where the integration step calls
    `D.integral (2 − 2ε) 2`.
  Original question: GE.15 takes the hard loop's `l_T` by `D`, and N's CDR
  ([N.U11]) averages `l̸_T … l̸_T` over the full `d − 2 = 2 − 2ε` transverse space. That is the
  `r = 0` case of [H1.d2], and it is exact only if the hard loop's integrand depends on `l_T` through
  `l_T²` alone. That holds for partonic targets (`k_T = 0`, G.37/G.38). In G.34 the target legs are
  4-dimensional Lebesgue integrals with `k_T ≠ 0`: e.g. the vertex correction has lines `l` and
  `l + k`, so it depends on `l_T · k_T` and is not isotropic about any centre. Options:
  - **(a) `r = 1`** (blueprint "Split the space": `V` = span of the external transverse momenta). Write
    `l_T = v ê + l_⊥` with `ê = k_T/|k_T|` and `v ∈ ℝ`, take `D.integral (2 − 2ε) 1`, and do the CDR
    over `l_⊥` in `d − 3` dimensions:
    `l̸_⊥ M l̸_⊥ ↦ (l_⊥²/(d − 3)) (γ^a M γ_a − n̸ M n̸̄ − n̸̄ M n̸ + ê̸ M ê̸)`.
    This needs a variant of `cdrTerm` with one extra fixed transverse vector (Agent N). At one loop
    there is one blob loop, so `r ≤ 1`; for `k_T = 0` it is the `r = 0` case.
  - **(b) `r = 2`**: `v ∈ ℝ²` is the whole physical `l_T`, and `ρ` is the magnitude in the `−2ε`
    extra dimensions. The CDR then runs over the extra dimensions only (`l̸_ε … l̸_ε`, normalization
    `1/(d − 4)`). This is the 't Hooft–Veltman split of the transverse space. It is uniform in the
    blob, but the `1/(d − 4)` normalization needs care (the `ρ²` coefficient is integrated against a
    `Γ(−ε)`-type measure).
  - **(c)** Keep `r = 0` and evaluate G.34 only where the hard part sees `k_T = 0`, i.e. after the
    approximator. That changes what G.34 means, so it is not acceptable without a decision.
  - **G's recommendation: (a).** It is the minimal `r` for one blob loop, and it reduces to the
    existing pipeline at `k_T = 0`. The chain layer GE.E20– is written for any split: it takes the
    4-dimensional part of the hard loop's `l_T` as a vector and puts the regulated part in N's `lT`
    atom. (GE.15, G.34, [H1.d2], N.U11)
