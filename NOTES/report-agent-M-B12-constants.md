# Agent M report: B12 option (iii) constants, and B12.5 (cut line, H5 per sum of cuts)

Status: REPORT plus Lean for the project lead (2026-12-03), wave 3 (`NOTES/plan-wave3.md`, agent M,
items (1) and (4)). **No statement is changed.** New Lean file `DISFact/Graphs/SchemeConstants.lean`
(proved, no `sorry`), check script `scripts/b12_dtrace.py`.

## 0. Summary

1. **Constants (done).** Feynman gauge, massless quarks, `d`-dimensional Dirac algebra (Q-M3):
   - current vertex: UV coefficient / `d`-dim tree `= 2(1 − x) + 2ε`; `ρ_V = 1 + 2ε`;
     **`μ_V² = μ_r² e²`**;
   - quark self-energy: UV coefficient `∝ (1 − ε) k̸` after the `x` integral; **`μ_Σ² = μ_r² e^{−1}`**.
   - [G.35s.1] proves that with `μ_γ² = μ_r² e^{ρ₁/ρ₀}` the dim-reg value of the subtraction is
     the MS-bar counterterm plus `O(ε)`.
2. **B12.5 (recommendation needs the lead).**
   - **Cut line in G.34:** an LSZ rule. Cut-line self-energy and counterterm insertions are
     amputated. Each cut massless line carries the residue `R = 1 − ct(ctQuark f 1)` (half per side),
     and the real emission cut through the self-energy is an ordinary graph. This is the spectral
     decomposition of the cut dressed propagator.
   - **New finding (B19 proposed): for a real target the final-state singularity `K² = (k + q)² → 0`
     lies inside the target-leg integration.** The virtual graphs sit on `δ(K²)`, and the real
     emission behaves like `(K²)^{−1−ε}` there. Their sum is a plus distribution in the target-leg
     variable.
     - For G.34 this needs an `ε`-continuation of a target-leg integral, which the 2026-12-02
       decision excludes.
     - In 4 dimensions (G.35/H5) the combination is not a function, so `integrable` fails per graph
       *and* per sum of cuts at fixed light-front variables.
     - Either fix needs a regularity (Hölder) clause in H3, or Collins' uncut forward amplitude with
       the final-state contour deformed (consistent with B15 (b′)).

## 1. The constants (B12 option (iii), Q-M3)

### 1.1 Mechanism ([G.35s.1])
At fixed `x = l⁺/k⁺`, the subtraction of subgraph `γ` is `a_γ(x, ε)/(l_T² + μ_γ²)`, with `a_γ` the
large-`l_T` coefficient of the residue-evaluated integrand, computed in `d` dimensions. Its
transverse integral is the tadpole [P0.M1], `π^{1−ε} Γ(ε) μ^{−2ε}`. With `dᵈl/(2π)ᵈ` and
`g² μ_r^{2ε}`, every `ε`-dependent factor combines into `(4π)^ε Γ(ε) (μ_r²/μ²)^ε`. The residue
factor and `dl⁺ = k⁺ dx` carry no `ε`. Normalize to the counterterm structure (the `d`-dimensional
reduced graph): `ρ(ε) = ∫₀¹ a_γ dx / (ct structure) = ρ₀ + ρ₁ε + O(ε²)`. Since
`(4π)^ε Γ(ε) = S_ε Γ(ε)Γ(1 − ε) = S_ε (1/ε + O(ε))`,

`DR[s_γ] ∝ S_ε ρ₀/ε + (ρ₁ + ρ₀ ln(μ_r²/μ_γ²)) + O(ε)`.

The finite part vanishes for `μ_γ² = μ_r² e^{ρ₁/ρ₀}`. Lean: `tendsto_tuned_sub_msbar` [G.35s.1] (via
`G(ε) = Γ(1 − ε)Γ(1 + ε) e^{−cε}(ρ₀ + ρ₁ε)`, `G′(0) = 0`), `tunedMassSq` [G.35s.d1].

### 1.2 Current vertex ([G.35s.d2], [G.35s.2], [G.35s.3])
Handbag, left vertex, phase C (`k = (k⁺, 0, 0_T)`, `K⁺ = 0`). The lone `l⁻` pole is the `k − l`
line, `l⁻* = −l_T²/(2(1 − x)k⁺)`, residue factor `−πi/((1 − x)k⁺)`, and
`D_g D_{K−l} = l_T²(l_T² + x(1 − x)Q²)/(1 − x)²` (as in G's report §3.1). Traced numerator,
`−g_{μν}` projection (`P_μP_ν` vanishes in phase C), exact `d`-dimensional trace:

`N = [8(d − 2) + 4(4 − d)(d − 2)/(1 − x)] l_T² + 16(1 − x)(d − 2)` (units `Q² = 2`, `k⁺ = 1`).

At `d = 4` this is G's `8Q²(l_T² + (1 − x)Q²)`. The integrand has no `l_T⁴` term (pure log
divergence). The UV coefficient is `∝ (1 − x) n₂`. Divided by `tree_d = 4(d − 2) k·K`, it gives
`r(x) = 2(1 − x) + (4 − d) = 2(1 − x) + 2ε`, so `ρ_V = ∫₀¹ r = 1 + 2ε`, `ρ₁/ρ₀ = 2`,
**`μ_V² = μ_r² e²`**. The same `r(x)` holds for an off-shell collinear target leg (`k⁻ ≠ 0`,
`k_T = 0`). Not checked: `k_T ≠ 0` with `K⁺ ≠ 0` (phase T; two residue regions and the
instantaneous term `I_V`). If `ρ₁/ρ₀` turned out kinematics-dependent there, `μ_V` would become a
function of the target-leg momentum. That is still allowed by option (iii), since the subtraction
acts on traced scalar integrands.

### 1.3 Quark self-energy ([G.35s.d3], [G.35s.4])
`Σ(k)`, lines gluon `l` and quark `k − l`, `0 < x < 1`. Close on the quark pole (residue
`−πi/((1 − x)k⁺)`). Drop the instantaneous term (Q-G2). The gluon denominator there is
`−(v² + M²)/(1 − x)` with `v = l_T − x k_T`, `M² = −x(1 − x)k²`. With
`γ^α a̸ γ_α = −(d − 2) a̸` and odd terms in `v` dropped:

`Σ_on = −(d − 2)(πi/k⁺)[(1 − x)k̸_on + γ⁺ v²/(2(1 − x)k⁺)]/(v² + M²)`, `k̸ = k̸_on + γ⁺k²/(2k⁺)`.

- **Asymptote:**
  - a `v`-independent piece `γ⁺/(2(1 − x)k⁺)`: dim-reg value `0`, and needed in 4-d;
  - odd pieces: value `0`;
  - the log coefficient `a_Σ = −(d − 2)(πi/k⁺)[(1 − x)k̸_on + xγ⁺k²/(2k⁺)]`, with
    `∫₀¹ a_Σ dx = −(1 − ε)(πi/k⁺) k̸`.
- **Result:** the integral is covariant for every `ε`, so the finite part is `∝ k̸` and one mass
  tunes it. `ρ_Σ = 1 − ε`, **`μ_Σ² = μ_r² e^{−1}`**.
- **4-d check:** the subtracted integrand is integrable, with no `1/(1 − x)` left:
  `(1 − x)k̸_on + xγ⁺k²/(2k⁺)` times `[1/(v² + M²) − 1/(v² + μ²)]`, plus odd terms with a
  `1/v³` tail.

### 1.4 Remarks
- The vertex and self-energy constants differ (`e²` vs `e^{−1}`). That is fine: option (iii) tunes
  each subgraph type separately, and the Ward identity is not needed for R.15 (B12 report §3).
- The covariant gluon-mass example of the B12 report (`e^{−1/2}`) is a different subtraction
  (covariant, a pure zero mode in light-front form) and does not apply.
- Q-M3 matters here: with 4-dimensional numerators in the subtraction, `ρ₁` would change by the
  `ε` terms of `d − 2` and `4 − d`.

## 2. B12.5: the cut line and H5 per sum of cuts

### 2.1 The cut quark line in G.34 (dim reg)
- **Inclusive sum:** summed over all cuts, a dressed final-state line contributes its spectral
  function, `R δ⁺(K²) + ρ_cont(K²) θ(K²)`. Here `ρ_cont` is the real emission cut through the
  self-energy, already a separate cut graph. In massless dim reg the on-shell self-energy is
  scaleless, so `R = 1 + δZ_OS − c = 1 − c`, with `c = ct(ctQuark f 1)` pinned by `se_finite`.
- **Proposed rule (R-cut), the real-target version of Q-G1:** self-energy and counterterm
  insertions directly on a cut massless line are amputated (not valued as graphs). G.34 multiplies
  each cut massless quark (or gluon) line by `R` at the given order (`−c` at one loop, `−½c` per
  side).
- **Consistency:** this is the bookkeeping behind B16's pole count (`−c` from the cut line, `+δ₂`
  from the IR poles), and so behind W.1b. Lean: a docstring rule in G.34, plus either a graph
  predicate excluding such insertions from `disGraphs` or a G.34 clause valuing them `0`. The
  predicate needs "2-point insertion adjacent to the cut", which is awkward on half-edge graphs.
  **Recommendation:** value them `0` in G.34 and put the `R` factor on cut lines. This is a G.34
  body convention (G's PR), not a statement change.

### 2.2 New finding: final-state singularities sit inside the target-leg integral (B19)
For a real target, `K = k + q` with the target-leg momentum `k` integrated, by decision of
2026-12-02, as an ordinary 4-dimensional Lebesgue integral against `T.amp`, not continued.
- **Born and virtual graphs** carry `δ⁺(K²)`, which fixes `k⁺` (G's §7 item 3).
- **Real emission** (`γ*q → qg`) has `K² = ŝ > 0` with the final-state soft/collinear singularity
  `ŝ^{−1−ε}`, G's `(1 − z)^{−1−ε}`. In the real target `ŝ = K²` is a function of `k`, linear in
  `k⁺` near `K² = 0`.
- **Consequence:** the sum over cuts is the plus distribution `[1/K²]₊`-type in the target-leg
  variable, so the cancellation of final-state poles happens inside `∫ dk T.amp(k) (…)`.

Consequences:
1. **G.34:** `∫ dk⁺ T.amp (K²)^{−1−ε}` converges only for `Re ε < 0`. Taking `ε → 0` in `disSum`
   needs its `ε`-continuation (E2(b)-type, at an interior point of the target-leg domain). That is
   a continued target-leg integral, which the 2026-12-02 decision excludes. It also needs
   regularity of `T.amp` at `K² = 0` (a Taylor subtraction `T(k) − T(k̂)`). H3 gives decay only, no
   continuity (G flagged the same for B15/R3).
2. **G.35/H5:** in 4 dimensions the real graph `~ 1/K²` is not integrable at `K² = 0`, and the
   virtual graph is supported on `K² = 0`. Their sum is a distribution, not a function of the
   light-front variables.
   - **Per graph:** `integrable` fails.
   - **Per sum of cuts at fixed light-front variables:** it also fails. The cuts of one forward
     graph have different supports in `k`, so there is no common point at which to add them.
3. **Remainder:** `Γ − ∑_R C_R Γ` does not cancel it either. The hard approximator moves `k → k̂`,
   so `C_{R_H}` is singular at `K̂² = 0`, not at `K² = 0`.

Phase C (partonic) is unaffected: there `k` is fixed and `(1 − z)^{−1−ε}` is a `CoeffFn`
plus-distribution (Q-D5).

### 2.3 Options for B19 (need the lead)
- **(A) H3 regularity clause.** `T.amp` is Hölder continuous in the leg momenta, exponent
  `α > 0`, with constants under the same decay.
  - G.34: the target-leg integral is continued in `ε` by subtracting `T` at `K² = 0` (as E2(b)).
  - G.35/H5: the virtual and real cuts are combined with a final-state momentum mapping
    `k → k̂(K² = 0)`, an integrand-level plus prescription `(T(k) − T(k̂))/K²`, integrable by
    Hölder.
  - H5 `integrable` is then stated per sum of cuts of each forward graph, with the mapping.
  - Changes H3 (a strengthening) and the 2026-12-02 decision "target legs not continued"
    (partially). Also serves R3 and B15's `η → 0` limit.
- **(B) Uncut forward amplitude (Collins).** State H4/H5, G.35 and R.15 for the forward Compton
  amplitude `T^{μν}`, with the final-state contour deformed away from the final-state poles. They
  are not pinched for spacelike `q`, so the deformation is the same mechanism as B15 (b′). Then
  `F` is the discontinuity in `q·P`.
  - No H3 regularity needed for the final state.
  - Large redesign of G.34/G.35, `disGraphs` (uncut graphs) and R.12 (`F` as a discontinuity).
- **(C) Defer.** Keep phase C only for G.35/H5 and leave R.15 for real targets open.

**Recommendation:** (A). It is the smallest change, it keeps the cut-graph structure and the
light-front `disIntegrand`, and the same regularity is needed for B15's `η → 0` and for R3.
Choose (B) only if B15 REVISIT ends up needing the uncut amplitude anyway. I have not checked
whether one Hölder exponent suffices at all one-loop final-state singular points (soft and
collinear at `K² → 0` coincide there). That is the first item if (A) is chosen.

### 2.4 Answer to the plan's question
"Should H5 `integrable` be stated per sum of cuts of each forward graph?"
- **Not by itself.** Per-sum-of-cuts at fixed light-front variables does not make the final-state
  singularity integrable (§2.2(2)).
- It works together with an integrand-level final-state mapping, and that needs (A). Or else
  switch to (B).
- The lead's review of PR #8 already noted that per-sum-of-cuts does not fix B15 (timelike legs).
  B19 is a second, independent reason.

### 2.5 After the decision on B19 (option (A), PR #18)
- **One Hölder exponent suffices at one loop.** Near `K² → 0` the summed cuts are at worst
  `[ln^m(K²)/K²]₊`. Soft and collinear coincide there, giving one pole times powers of logs and no
  higher power. `collinearDist` is linear in `Δk⁺`, and so is `K²`, so `holder` gives
  `|T(k) − T(k̂)| ≲ (K²)^α` (times decay weights). Then `∫₀ t^{α−1}|ln t|^m dt < ∞` for all
  `α > 0`.
- **G.34:** the target-leg integral is continued in `ε` by subtracting `T` at `K̂² = 0`,
  `∫ (K²)^{−1−ε}(T(k) − T(k̂)) + T(k̂)·(continued power integral)`. It is analytic for
  `Re ε < α`, a neighbourhood of `0`.
- **Mapping:** `k → k̂` changes only `k⁺` (so `K̂² = 0`). It keeps momentum conservation across
  the cut, and for `x` in the interior it keeps the margin of `InteriorConserving`.
- **The R-cut rule (§2.1) is unchanged.** It is the LSZ convention on the cut line. With (A), the
  virtual cut (`R δ⁺(K²)`, evaluated at `k̂`) and the real cut combine through the mapping.
- **H5 per sum of cuts, adjusted.** The per-sum-of-cuts form now works, but only for the
  *mapped* combination (real at `k` plus virtual at `k̂` with the plus prescription), not for a
  plain sum at fixed variables. Proposal: G.35 forms this combined integrand for the final-state
  cuts of each forward graph (in G's `disExpr`, PR #14), and H5 `integrable` is stated for it.
  Whether that changes the statement of H5 depends on how G indexes `disIntegrand`:
  - if the combined integrand is attached to one representative graph and the others get `0`, H5
    keeps its form;
  - otherwise H5 must quantify over forward graphs.
  This needs the lead's decision once G's PR shows the indexing.

## 3. Decisions needed
1. B12.5 cut-line rule (R-cut) for G.34: amputate cut-line self-energy and counterterm insertions
   (value `0`) and put the residue factor `R = 1 − ct(ctQuark f 1)` on cut massless lines.
   Coordinate with G (`agent-g-graph-values`).
2. B19: **DECIDED (lead, 2026-12-03): option (A)**, implemented in PR #18 (`CollinearScaling.holder`).
   REVISIT (B). The earlier "moved to phase T" is superseded. See §2.5.
3. Whether the vertex constant should be checked in phase-T kinematics (`k_T ≠ 0`) before G.35 is
   written for real targets.

## 4. Lean items (`DISFact/Graphs/SchemeConstants.lean`, all proved)
- [G.35s.d1] `tunedMassSq`;
- [G.35s.d2] `vertexUVRatio`;
- [G.35s.d3] `selfEnergyUVRatio`;
- [G.35s.1] `tendsto_tuned_sub_msbar`;
- [G.35s.2] `integral_vertexUVRatio`;
- [G.35s.3] `tunedMassSq_vertex`;
- [G.35s.4] `tunedMassSq_selfEnergy`.
