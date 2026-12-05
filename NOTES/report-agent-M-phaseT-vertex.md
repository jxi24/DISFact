# Agent M report: phase-T check of the option (iii) vertex constant (#13 decision 3)

Status: REPORT for the project lead (2026-12-03). **No statement is changed.** New: the generic
lemma [G.35s.5] in `DISFact/Graphs/SchemeConstants.lean` (proved) and the check script
`scripts/phaseT_vertex.py` (pure Python, exact rational algebra, about 80 s).

## Decision (project lead, 2026-12-04)
Option (iii′) adopted for G.35. The [G.35s.d2]/[G.35s.3] docstrings now say "exact phase-C
integrand only". The G.35 docstring says "compensator" instead of "tuned IR mass", and the R.15
docstring cites (iii′). These are wording changes only; no Lean statement or type changed. The
4-d remainder in H5/R.15 is unchanged.

## 0. Answer

**No: a single scalar `μ_V` does not work in phase T.** For a real target (`k_T ≠ 0`, `K⁺ > 0`),
the `l⁺`-integrated UV coefficient of the light-front current vertex, with `ū(K)` on the left, is

`A^μ = ½(1 − ε) γ^μ_∥ + ½(1 − 2ε) γ^μ_⊥ + ε (K⁻/k⁺) n̄^μ γ⁺ + O(ε²)`

in a common normalization, where `∥ = {+, −}`, `⊥` is transverse, and `n̄^μ` selects the `μ = −`
component.
- At `ε = 0` it is covariant: `A^μ = ½γ^μ`, the MS-bar pole, as Lorentz invariance requires. This
  is also the main check of the code.
- At `O(ε)` it is not. The longitudinal and transverse components carry different coefficients,
  and the `μ = −` component picks up `ε (K⁻/k⁺) γ⁺`, which depends on the kinematics. So the finite
  part of the subtraction's dim-reg value differs from the MS-bar counterterm by a non-covariant
  matrix. One scalar mass can only remove a multiple of `γ^μ`.
- The closed form matches to `10⁻¹⁵` over 4 kinematics × 4 values of `ε` × 4 components
  (Gauss–Legendre in `l⁺`, converged).

**Recommendation: option (iii′), a generic finite compensator.** Subtract at `μ = μ_r` and add the
finite, integrable term `−∂_ε ā_ε(l⁺)|_{ε=0} · b(l_T²)`, where:
- `ā_ε(l⁺)` is the angular-averaged `|l_T|⁻²` coefficient, computed in the same `d`-dimensional
  word algebra (Q-M3, Q-G6) as the integrand;
- `b` is a normalized bump with dim-reg value `B(ε) → 1`, for example
  `b = μ_r²/(π(l_T² + μ_r²)²)`.

[G.35s.5] (proved) says this reproduces the MS-bar counterterm up to `O(ε)`, entrywise for
matrix-valued coefficients. It needs no proportionality to `γ^μ`, no closed form and no tuning.
It applies the same way to the self-energy and to any kinematics. The tuned-mass lemma [G.35s.1] is
the special case `ρ′(0) = 0`. Adopting it **changes the wording of the G.35 docstring** (approved
text: "tuned IR mass"), so the lead needs to decide.

## 1. Method (`scripts/phaseT_vertex.py`)

**Setup**
- Feynman gauge, massless quarks. Vertex `γ^α (K̸−l̸) γ^μ (k̸−l̸) γ_α`, using
  `γ^α X γ^μ Y γ_α = −2 Y γ^μ X + (4 − d) X γ^μ Y` (exact in `d`).
- Kinematics: `k = (k⁺, k⁻, k_T)` off shell; `q = (q⁺, q⁻, 0_T)`; `K = k + q` on shell (cut),
  `K⁺ ∈ (0, k⁺)`, `K_T = k_T`.

**Light-front split (Q-G2, G's report §4.2)**
- `p̸ = p̸_on + γ⁺ D/(2p⁺)` on both quark lines.
- `on⊗on`, `on⊗inst` and `inst⊗on` are kept: they have `l⁻`-independent numerators over at least
  two denominators.
- Only `inst⊗inst` (`I_V`, a single denominator) is dropped.

**`l⁻` integrals by residues**
- Region I, `0 < l⁺ < K⁺`: the lone pole is the gluon.
- Region II, `K⁺ < l⁺ < k⁺`: the lone pole is the `k − l` line.
- The `on⊗inst` term with `D_g D_{K−l}` vanishes in region II, where both poles are on the same
  side.

**UV coefficient**
- Write `l_T = λw`, `|w| = 1` in `n = d − 2` dimensions.
- Expand in `u = 1/λ` with exact series whose coefficients are polynomials in `s = w·k̂_T`, and
  take the `λ⁻²` coefficient.
- Average over the angles in `n` dimensions (pairings with weight `1/(n(n+2)…)`). Transverse
  contractions `Σ_i γ^i R γ^i` are done in `n` dimensions recursively.

**Algebra and test**
- Clifford algebra on `γ⁺, γ⁻, γ^e, γ^p` (`e ∥ k_T`), open index `μ ∈ {+, −, e, p}`.
- Test: does `K̸ A^μ = c K̸ γ^μ` hold?

## 2. Results

| | `ε = 0` | `O(ε)` |
|---|---|---|
| `μ = +` | `½γ⁺` | `½(1 − ε)γ⁺` (covariant pointwise in `l⁺`) |
| `μ = −` | `½γ⁻` | `½(1 − ε)γ⁻ + ε(K⁻/k⁺)γ⁺` |
| `μ = e, p` (transverse) | `½γ^i` | `½(1 − 2ε)γ^i` |

**Pointwise in `l⁺`** the coefficient is not covariant, as expected for light-front variables.
In the first kinematics tested, the `μ = p` residual is constant in region I, and in region II it
is `−K⁺/(k⁺ − K⁺)` times that. They cancel only after the `l⁺` integral.

**Phase C is a singular limit (a zero mode).** For `K⁺ → 0` at fixed `K⁻`:
- region I, of width `K⁺`, still contributes a finite, almost `ε`-independent amount (`→ 1` in
  these units);
- region II alone tends to `−½(1 + 2ε)`, which is exactly the phase-C result of #13
  (`ρ ∝ 1 + 2ε`).

So the #13 phase-C computation was right for the exact phase-C integrand, but that integrand
misses a piece that sits at `l⁺ = 0` when `K⁺ = 0`. In phase C its poles mix with the `x → 0`
endpoint (G's `Γ(−ε) x^{−1−ε}` term), so the transverse asymptote alone does not isolate the UV
pole there.
- **Consequence:** `μ_V² = μ_r² e²` [G.35s.3] applies only to the exact phase-C light-front
  integrand, and no 4-dimensional integrand uses it: `disIntegrand` is the real target, with
  `K⁺ > 0`, and region terms are evaluated in dim reg. It should not be hard-coded in G.35.
- The self-energy constant `μ_Σ² = μ_r² e⁻¹` [G.35s.4] was derived for general kinematics and stays
  valid. Its coefficient `∝ (1 − ε)k̸` is covariant for every `ε`.

**Side observation, for H4/H5:** for a real target `K⁺ = k_T²/(2K⁻) ~ m²/Q²`. Region I is a
narrow spike of height `~ 1/K⁺` in `l⁺`, integrable for `K⁺ > 0`. Its contribution is finite and
`Q`-independent, as the zero-mode limit shows. The envelope of H4 has to accommodate it.

## 3. Options (lead decision)

- **(iii′) Generic compensator. Recommended.**
  - Subtraction:
    `s_γ = [degree-0 + odd terms] + a_γ,ε(l⁺, ŵ)/(l_T² + μ_r²) − ∂_ε ā_γ,ε(l⁺)|₀ · b(l_T²)`.
  - The first two terms have dim-reg value `0`. The third carries the pole with no finite part at
    `μ = μ_r`. The fourth cancels the finite part. All four are integrable in 4 dimensions.
  - Proved: [G.35s.5].
  - Cost: G computes `∂_ε ā` from the `d`-polynomial coefficients of the word reduction, which is
    exact. Statement change: G.35 docstring only.
- **(iii) with a matrix-valued closed-form compensator.**
  - Keep `μ_V` scalar and add the explicit finite matrix
    `δ^μ = −½ γ^μ_⊥ + (K⁻/k⁺) n̄^μ γ⁺` (relative to `ρ₁/ρ₀ = −1`, i.e. `μ_V² = μ_r² e^{−1}` for the
    covariant part).
  - Cost: it relies on the conjectured closed form. It is verified numerically, not proved, and is
    one-loop and Feynman-gauge specific.
- **Not viable: a kinematics- or `T`-dependent scalar mass.** Solving for a scalar mass after
  tracing with `T.amp(k)` fails wherever the traced tree vanishes, and is ill-behaved near there.

## 4. Lean
- **[G.35s.5]** `tendsto_compensated_sub_msbar`: for `ρ` differentiable at `0` with
  `ρ′(0) = ρ₁`, and `B → 1`,
  `(4π)^ε Γ(ε) ρ(ε) − ρ₁ B(ε) − S_ε ρ(0)/ε → 0`.
- Existing [G.35s.1]–[G.35s.4] stay true. The docstrings of [G.35s.d2] and [G.35s.3] already say
  "phase C". After the lead decides, they should note that phase C is the exact-`K⁺ = 0`
  integrand and not the limit of the real-target one.

## 5. Follow-ups to the lead's review (2026-12-04)

**Lean ([G.35s.d4]–[G.35s.d8], [G.35s.6]–[G.35s.8], all proved or definitions):**
- `uvSubtraction F μ ε t = uvLead (F ε) + uvLogCoeff (F ε)/(t + μ²) − uvCompensator F · uvBump μ t`
  is the definition G calls per `UVSub` entry at `r = 0` (posted on #14). The vertex and the
  self-energy use the same mechanism.
- Obligation 1: `(M²/π) ∫ dˢk (k² + M²)^{−2} → 1` as `s → 2` for `radialDimReg` [G.35s.6].
- Obligation 2: `∫ dˢk (k² + M²)^{−1} = π^{s/2}Γ(1 − s/2)M^{s−2}` near `s = 2` [G.35s.7]. At
  `s = 2 − 2ε` this is `(4π)^ε Γ(ε) ρ_M(ε)`, with `ρ_M` analytic. The `d`-polynomial word
  coefficients times `ρ_M` then give the differentiable `ρ` of [G.35s.5].
- Self-energy cross-check: the compensator `ρ′(0)` equals `ρ(0) log(μ_Σ²/μ_r²)` [G.35s.8].

**End-to-end check (item 4): a problem at exact `K⁺ = 0` (B21).** Before running H's oracles I
checked how the subtraction behaves where the region-term hard parts live: phase C, `K̂⁺ = 0`.
Splitting the regions as `K⁺ → 0` (`scripts/phaseT_vertex.py`, `K⁻` fixed):

| component | region I (`0 < l⁺ < K⁺`) | region II | total |
|---|---|---|---|
| `μ = ±` | `→ 0` | `→ ½` | `½` |
| `μ = e, p` (transverse) | `→ 1` | `→ −½` | `½` |

The zero mode sits only in the transverse components. At exactly `K⁺ = 0` the transverse
asymptote's pole is `−½` instead of `½`. The `−g_{μν}` projection in phase C sees only transverse
components (the longitudinal traces vanish), so the phase-C traced asymptote has the wrong pole.
The `ε`-dependence agrees with #13's phase-C result (region II alone `∝ 1 + 2ε`). The overall
sign cannot be compared directly between the two scripts, which strip different prefactors; the
split above, within one script, fixes it. A compensator fixes finite parts only.
- `disIntegrand` (`K⁺ > 0`) is fine.
- Region-term hard parts built as `T_H` of the subtraction are not.
- H's oracle comparison through (iii′) would therefore fail for the hard vertex unless the zero
  mode is restored. I have not run H's oracle scripts; this precheck decides what must be
  compared first.
- Options in `NOTES/blockers.md` B21. Needs the lead and Agent I.

**H4/H5 (item 5):** the subtraction terms sit at `l_T ~ μ_r` (fixed as `Q → ∞`), as under (iii).
The region-I spike has width `K⁺ ~ m²/Q²` and a finite, `Q`-independent contribution. Both must be
covered by the H4 envelope and the H5 bounds; recorded for Agent I and whoever states the
envelope.

**Beyond one loop (item 6):** one compensator per divergent subgraph; added to B1.

## 6. B21 check (B21 agent, 2026-12-04)

The lead decided B21 as option (b), conditional on two checks (#22). Result, in full in
`NOTES/blockers.md` B21 (script `scripts/b21_check.py`, pure Python, < 1 s):
- **Condition 1 fails per graph.** At the hard kinematics `K̂⁺ = 0`, the hard part of the vertex
  remainder integrated over `l_T` is `h(x) = π (1 − x)²/x · log(μ²/(x(1 − x)Q²))`, `x = l⁺/k⁺`,
  not integrable at `x → 0`. It is the soft (Sudakov) endpoint: the light-like Wilson line's
  `1/(n·l)` in `C_cΓ` against `T_HΓ`'s collinear scale. It is independent of `s` and of B21's
  pole mismatch. Adding the collinear term at a real target leg leaves `π log(Q²/|k²|)/x` below
  `x ~ K⁺/k⁺`, where `Γ` is cut off. It should cancel against real emission only per sum of cuts
  (B12.5, B19 (A) mapping). Options for the lead in B21.
- Found on the way: **B23**, the evaluator's K-gluon has the opposite sign to Collins (11.6)/Q13
  (with it, `C_c` doubles the collinear singularity); **B24**, the evaluator's `T_H` keeps `k⁺`,
  so the hard final quark is off shell (`K̂⁺ = K⁺ > 0`) and `C_cΓ` has a pole at `l⁺ = K⁺`.
- Condition 2 is moot per graph while `∫ r` does not exist; its reduction under G's
  implementation of (b) is recorded in B21.
- Item 4 of the review (end-to-end oracle check): H's `vertex_lf.py` passes, i.e. the light-front
  dim-reg evaluation of the hard vertex at `K̂⁺ = 0` (what region terms use under (b)) reproduces
  the textbook form factor. The comparison "through (iii′)" is not meaningful at `K̂⁺ = 0`
  (that is B21), and the `K⁺ > 0` side waits for the decision on condition 1 and on B24.
