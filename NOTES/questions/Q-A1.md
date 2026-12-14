<!-- section: Assembly (agent a1-coeff, 2026-12-13) -->
- **Q-A1 — How [A.1] `coeff` takes `ε → 0` of a `CoeffFn`, and which partonic sums it uses. OPEN.**

  Affects: [A.1] `coeff` (TODO-def), [A.2] `coeff_zero_gluon`, [A.3] `coeff_regular`,
  [P5.1.h2] `coeff_regular_oneLoop`, [P4] `tendsto_sum_regionTermValue`.

  **Settled.** Q-H2d5 (2026-12-07) confirms `coeff` comes from on-shell partonic targets.
  The docstring gives the recursion at `ε ≠ 0`:
  `C^{(j)}_a = F^{(2j)}_{partonic a}(μ_r) − ∑_{l<j} ∑_b C^{(l)}_b ⊗ f^{(2(j−l))}_{b/a}(μ_f; μ_r)`,
  followed by `ε → 0`. Q15 fixes the target space `c δ + [g]₊ + h`. Q-D5 makes the partonic values
  `CoeffFn`-valued. [G.37]/[G.38] are defined at orders 0 and 2, except the gluon-in-gluon PDF
  (B44). The order-2 sums `partonicDISOrderTwo` and `partonicPDFOrderTwo` include the
  external residue.

  **Not settled.** Each gap below changes the value of `coeff` or decides whether [A.2] holds.
  1. **What `ε → 0` means for a `CoeffFn`.** A `CoeffFn` is a representative, not a distribution.
     For example, `⟨1, 1, −1⟩ = δ + [1]₊ − 1` pairs to zero.
     - (A) *Distributional limit, by choice.* `coeff j` is some regular `C` such that, for every
       `x ∈ (0,1)` and every smooth `φ`, the subtracted ε-functional tends to `conv C φ x`.
       Use the junk value `0` if no such `C` exists. The subtraction can be written with nested
       `conv` (`(C ⊗ f_{b/a}) ⊗ φ = C ⊗ (f_{b/a} ⊗ φ)`), so no `CoeffFn ⊗ CoeffFn` is needed.
       This form fits [P4]. [A.3] and [P5.1.h2] become trivial, and the content moves to [P4]:
       there must be a regular limit, and the pairing must be extended from smooth tests to the
       PDFs (B37). [A.2] (`= 0`, an equation between representatives) needs a tie-break.
       For example: prefer the unique `δ`-only representative when one satisfies the predicate.
     - (B) *Componentwise limit* (`limUnder (𝓝[≠] 0)` of `delta`, and pointwise of `plus z`,
       `reg z`) of a canonical ε-representative. H2 already treats `Z` componentwise
       (`Valid.Z_msbar`), and [H.C2] writes `(1−z)^{−1−ε}h` as `⟨∫g, g, 0⟩`, which has the right
       pointwise limit. [A.2] follows directly. This needs a new definition `CoeffFn.mconv`, a
       canonical representative of the Mellin product of two `CoeffFn`s. `[g]₊ ⊗ [k]₊` does not
       split termwise, since the separate `∫ k` diverge, so this formula needs a derivation and
       approval. It is also needed in the partonic renormalized PDF `Z ⊗ f^{bare}`. The result is
       correct only if every ε-representative keeps the endpoint singularity under the plus sign,
       with the poles in `delta`.
  2. **Partonic order-`2n` sums for `n ≥ 2`.** Here the external residue `R^{(m)}` also multiplies
     lower-order graphs, as `treeResidue` does at order 2. No convention exists for this yet. It
     only matters for `j ≥ 2`, where [G.37]/[G.38] are still `sorry` anyway.
  3. **Scales.** `coeff` takes `rr = μ_r/Q` and `rf = μ_f/Q`, but the partonic values take
     absolute `Q, μ`. The natural choice is `Q = 1`, `μ = rr`, and `couplingPow … (rf/rr)`. [P4]
     then needs a scaling lemma. (The agent would take this choice itself.)

  **Recommendation.** (A) for item 1, with the `δ`-only tie-break, because it needs no new
  convolution and matches the [P4] pairing. For item 2: the plain graph sum for `n ≥ 2`, with
  the residue convention left to the higher-order [G.37]/[G.38] work. Either way P5.1 keeps
  `sorryAx` through [G.37] and [G.38] (the higher-order `sorry` branches inside the definitions)
  until those are completed or restricted.

  Not done (agent a1-coeff stopped here): `coeff` stays `sorry`, and [A.3] and [P5.1.h2] are
  open.

**Decision (project lead, 2026-12-13): option (A), distributional limit by choice.** `coeff` is a
chosen regular `CoeffFn` whose pairing with every smooth test function is the limit of the subtracted
ε-pairing (else 0), with a tie-break that prefers the δ-only representative so that [A.2]
`coeff_zero_gluon` can hold. Partonic sums at order 2n with n ≥ 2: the plain graph sum for now; the
external-residue convention is left to the higher-order [G.37]/[G.38] work. Scales as the agent
proposed (Q = 1, μ_r = rr, ρ = rf/rr).

**Implemented (agent a1-coeff2, 2026-12-13, branch `agent-a1-coeff-def`).** `coeff` = `coeffRec`
(strong recursion on `j`) of `chooseCoeff (IsCoeffLimit (coeffEpsPairing …))`. Test functions:
`ContDiff ℝ ⊤` maps `ℝ → ℂ`, every `x ∈ (0,1)`. Partonic sums `partonicDISSum`/`partonicPDFSum`
(order-two sums at `k = 2`, plain graph sums otherwise); renormalized partonic PDF paired with `φ`
by nested `conv` (`partonicPDFRenConv`, mirrors `pdfRenEps`). [A.2], [A.3], [P5.1.h2] proved.

**Approved (project lead, 2026-12-13):** the filled [A.1] `coeff` definition of PR #149 (`coeffRec` /
`chooseCoeff` / `IsCoeffLimit`) is approved. With it, [A.3] and [P5.1.h2] hold by construction; the
existence of the regular limit and the extension of the pairing to the PDFs (B37) are the content of [P4].
