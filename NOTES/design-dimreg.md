# Design: dimensional regularization and numerator algebra, following Peskin & Schroeder App. A.3–A.4

Status: APPROVED by the project lead (2026-12-02): method (c) as directed, (d) the d-dimensional
contraction fields, and the P0.5 change. It resolves Q-A1 (blocker B3) and Agent B's
open question on `DiracTraceRules`.

Reference: Peskin & Schroeder, *An Introduction to QFT* (1995), App. A.3 (numerator algebra,
eqs. A.27–A.30) and A.4 (loop integrals, eqs. A.39–A.48). The project lead's photos of these pages
are in `refs/peskin/` (gitignored, local only). Docstrings cite equation numbers only and do not
quote the book.

## 1. Method (project lead, 2026-12-02)
The d-dimensional master integrals A.44–A.48 are computed as follows:
1. Do the angular integral over the unit sphere at integer dimension.
2. Continue the area `Ω_d = 2π^{d/2}/Γ(d/2)` analytically to complex `d`.
3. Do the remaining radial integral as an ordinary one-dimensional integral, continued
   analytically in `d`.

This is the existing radial construction (`DimReg/Radial.lean`, `DimReg/Continuation.lean`):
- `sphereArea_natCast` (P0a.1) is step 2;
- `radialDR_propagator` (P0.13) is the Euclidean form of A.44.

So the construction is kept, not replaced.

## 2. Pieces
**(a) Feynman parameters (A.39, A.40).** These are exact identities of real integrals, for
denominators with positive real part (Euclidean). They are proved with Lebesgue integrals over the
simplex, with no dim reg involved. New file `DimReg/FeynmanParam.lean`:
- [P0.F1] two denominators, A.40;
- [P0.F2] `n` denominators, A.39, by induction on `n`.

**(b) Euclidean master formulas (A.44–A.48 after Wick rotation, A.43).** With `ℓ_E² ≥ 0`, `Δ > 0`
and `d = 4 − 2ε`, each formula holds for any `D` satisfying the Wilson axioms:
- [P0.M4] `∫ d^dℓ_E (ℓ_E² + Δ)^{−n} = π^{d/2} Γ(n − d/2)/Γ(n) Δ^{d/2−n}`. This is the tadpole
  P0.M1, already proved, in this normalization.
- [P0.M5] the same with an `ℓ_E²` numerator: `π^{d/2} (d/2) Γ(n − d/2 − 1)/Γ(n) Δ^{d/2−n+1}`.
- [P0.M6] the same with an `(ℓ_E²)²` numerator.
- [P0.M7] symmetric integration (A.41, A.42): tensor numerators reduce to scalar ones with
  `g^{μν}/d` and `(g g + g g + g g)/(d(d+2))`. In our setting the `r` physical components are
  explicit and the continued `s`-dimensional part is radial. So the statement is that odd
  numerators vanish, and that `v_i v_j → δ_ij v²/s` within the continued part.
- [P0.M8] completing the square, `ℓ → ℓ + xp`: translation invariance, already a Wilson axiom.

The `(2π)^{−d}` and `i` factors of the Minkowski table (A.44–A.48) are put in by the graph-value
definitions (TODO-defs G.34–G.38), not inside `DimReg`. **No Wick rotation** (decision of the
project lead, 2026-12-02, B11): `k⁺, k⁻` stay real integrals with `+i0` propagators and only the
transverse integral is continued, so these Euclidean formulas apply to the transverse integral
(effective mass `M² − i0`).
Target-leg (blob) integrals are not continued; they stay 4-dimensional (project lead, 2026-12-02).
The extension to complex masses and emission phase space is B11 item 2, moved ahead of B3:
`NOTES/design-dimreg-dis-class.md`.

**(c) Repair of the construction, B3 (Q-A1; method decided by the project lead 2026-12-02): UV
and IR continued separately.**
- Split the radial integral at `ρ₀ > 0`:
  - the IR piece `∫_0^{ρ₀}` converges on a right half-plane in `s`;
  - the UV piece `∫_{ρ₀}^∞` converges on a left half-plane in `s`.
- **Each piece is continued separately from its own half-plane**, and the value is the sum of the
  two continuations.
- For a scaleless integrand `v^{s−1−2b}`:
  - the IR piece is `ρ₀^{s−2b}/(s−2b)`, the "1/ε_IR" pole;
  - the UV piece is `−ρ₀^{s−2b}/(s−2b)`, the "1/ε_UV" pole;
  - their sum is identically 0. This is the standard treatment of the scaleless tadpole.
- Linearity on the admissible span then holds: all IR pieces of a finite sum converge together on
  a common right half-plane, all UV pieces on a common left half-plane, and analytic continuation
  is linear.
- The current definition instead continues the whole split integral from the set where *both*
  pieces converge at once, which is empty for scaleless terms. That is B3.
- Continuing each piece uses the asymptotic expansions near `0` and `∞`
  (`RadialAdmissible`, P0.8–P0.12). Independence of `ρ₀` is P0.4.
- This changes `radialDimReg` / `splitIntegral` / `splitConvergence` (P0.d*), as directed by the
  lead. It replaces Agent A's design D2 (auxiliary regulator), which is no longer needed.
- It is off the critical path: it is done after the massless one-loop case works, since the defect
  needs massive summands (project lead, 2026-12-02; the earlier reason, that the proofs use only the
  Wilson axioms, lapsed with B11).

**(d) Numerator algebra (A.27–A.30, plus their d-dimensional versions in A.4).**
- `DiracTraceRules d` gains contraction fields valid in `d` dimensions, with `g^μ_μ = d`:
  - `γ^μ γ_μ = d`;
  - `γ^μ a̸ γ_μ = −(d−2) a̸`;
  - `γ^μ a̸ b̸ γ_μ = 4 a·b − (4−d) a̸ b̸`;
  - `γ^μ a̸ b̸ c̸ γ_μ = −2 c̸ b̸ a̸ + (4−d) a̸ b̸ c̸`.
- At `d = 4` these reduce to A.29.
- They are stated with our `d = 4 − 2ε`. Peskin's A.4 uses `d = 4 − ε` with `ε` defined
  differently, so the formulas are written in terms of `d` only.
- Trace reversal (A.28) becomes a field or a lemma.
- `γ⁵` and `ε^{μνρσ}` (A.27, last three, and A.30) are **not** added: unpolarized
  one-photon-exchange DIS needs no `γ⁵` (Q2: `tr 1 = 4`, NDR not needed).
- The explicit `d = 4` model (`DiracModel4`, Agent B) must also satisfy the new fields at `d = 4`,
  which keeps the structure non-vacuous.

## 3. P0.5 (approved 2026-12-02)
Drop the unused hypotheses `s ∉ poles` from P0.5 `radialDR_indep_expansion`, which strengthens it.
Agent A's `radialDR_indep_expansion'` already proves it.

## 4. Amendment (project lead, 2026-12-02, after Agent F's counterexample)

**B3 — split at every singular point.** The §2(c) rule fails for a translated massless propagator
`1/((v+p)² + k_⊥²)^b` with `|p| > ρ₀`: the singular point `v = −p` lies in the "UV" region, so that
piece converges for no `s` (Agent F, `NOTES/agent-F.md`). Decision:
- "IR" pieces are neighbourhoods of **each** point where the integrand is singular: the origin and
  each `−p_i` of a massless propagator. Each is continued from `Re s` large.
- The "UV" piece is the region outside a radius beyond all of them. It is continued from `Re s`
  small.
- The value is the sum of the continuations. It must be proved independent of the radii.
- The scaleless cancellation (P0.B3a, proved) is unchanged.
- **Single-ball form (project lead, 2026-12-04, PR #28 comment 7412317584):** the IR pieces and
  the compact region between them may be merged into one ball `|v| < R` beyond every singular point,
  with the UV piece `|v| ≥ R` outside it. The region between the singular points is analytic in `s`.
  "Independent of the radii" is built into the definition as a stable radius ([P0.d37], [P0.d38]),
  so each generator must be shown to have one (part of P0b). Implemented in
  `DimReg/WilsonAxioms.lean` (`splitDR`) and `DimReg/SplitDR.lean`.

The work is a local continuation around each singular point (Agent A's radial machinery,
translated). The main theorems now use `radialDimReg` (B11, 2026-12-02), but this repair stays **off the
critical path** (project lead, 2026-12-02): the defect needs massive summands, so it is done after the massless
one-loop case works (scheduling note under B3 in `NOTES/blockers.md`).

**Concrete computations use the radial construction.** The Wilson axioms do not fix the value of a
massive propagator integral (it needs a Schwinger-parameter exchange of limits). So the master
formulas P0.M4–M6 hold for `radialDimReg`, not for an arbitrary `DimReg`. Decision:
- ~~the main theorems stay general (any `DimReg` satisfying the Wilson axioms)~~ **superseded
  (project lead, 2026-12-02, B11):** the main theorems use `radialDimReg` itself, because the Wilson
  axioms do not determine graph values containing the target amplitude or Minkowski propagators,
  so a general-`DimReg` main theorem is unprovable;
- concrete one-loop checks (one-loop H2, the textbook coefficient function) are stated for
  `radialDimReg` (now directly, no corollary needed);
- no extra axiom is added.

**P0.M7 (symmetric integration):** deferred to the Feynman-rule wave, where the tensor integrals
the graphs need are known.
